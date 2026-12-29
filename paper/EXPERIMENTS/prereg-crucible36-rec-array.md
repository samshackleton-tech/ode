# Pre-Registration: Crucible 36 — `[N]Record` SoA vs. AoS vs. Parallel Arrays

- **Pre-registered:** 2026-12-29 08:32 UTC (committed in git before any live model call)
- **Base commit:** `ed8a987e1575f1c6bab164e837b206621a5d817f` (`main`)
- **Deterministic seed:** `crucible36-rec-array-20261229`
- **Spend cap:** `$45.00` (hard stop in runner)
- **Runner:** `paper/EXPERIMENTS/c36_rec_array/run_c36.py` (`--workers 12`, `--max-rounds 6`, `temperature = 0.0`, `max_tokens = 8192`, `latest`-round history)
- **Grader:** Cold `ODE_PROOF_CACHE=0`, `--verifier both` (Lean 4 `odeverify` + Rust `ode-verify2`), exact pinned 52-char Accord contract ID match, plus 32-vector native x86-64 Linux C/ctypes execution oracle.

## 1. Scientific Question & Factorial Arms

Commit `5f899711` removed implicit Structure-of-Arrays (SoA) lowering of local `[N]Record` arrays (which had zero live uses and leaked mangled `tab__field` names). Crucible 36 empirically compares three candidate designs for local multi-field tables in Ode 2.0, factoring surface syntax from memory layout:

1. **`parallel` (live Ode 2.0 baseline):** Explicit separate parallel arrays (`var starts: [8]vartime u32; var cnts: [8]vartime u32`), one array per field. Zero compiler layout transformation; coder directly controls memory layout.
2. **`soa` (`[N]Record` lowered to Structure-of-Arrays):** Coder writes `record R { ... }`, `var tab: [N]R`, `tab[i].field`, and record-comprehension or per-field invariants (`tab[0..i] == [R { ... } for j in 0..N][0..i]` or `tab.field[0..i] == ...`). Lowered to separate contiguous per-field arrays (identical machine layout to `parallel`; diagnostics map back to `tab.field`).
3. **`aos` (`[N]Record` lowered to contiguous Array-of-Structures):** Identical `[N]Record` surface syntax as `soa`, lowered to one contiguous interleaved array (`[K*N]T` for homogeneous `K`-field records; `[S*N]u8` for heterogeneous records of natural byte stride `S`). Diagnostics map back to `tab`.

Comparing `parallel` vs. `soa` isolates **surface syntax** at fixed memory layout; comparing `soa` vs. `aos` isolates **memory layout** at fixed surface syntax.

## 2. Exact Artifact Digests (BLAKE3-256 base-32)

| Artifact | BLAKE3-256 ID | Bytes |
|---|---|---|
| `paper/EXPERIMENTS/c36_rec_array/rec_array_arms.py` | `yz5ank4bm4upxs2wymxy3rm3v2q35epf57nx3uuq7vkusvmioeya` | 36,520 |
| `paper/EXPERIMENTS/c36_rec_array/tasks.py` | `twd5jadkm76nfueu6jk7j4xuavu2jsjtlsuyucr2fuqnnyhkjsdq` | 20,755 |
| `paper/EXPERIMENTS/c36_rec_array/run_c36.py` | `ha26zfoyo2xrterxpoqabgelgfhmrf6xtzmkkioe53xkh5f7jcsq` | 17,405 |
| Lean 4 verifier (`odeverify`, Linux x86-64) | `tknixw4g77nehplpql3shh4h6htjpm6c6svcurclfskf32ptw4ua` | — |
| Rust verifier (`ode-verify2`, Linux x86-64) | `ahih5iz4rtdgasv5lqknxutn4dljqlrqbzw4f3zogtbjf5gxupgq` | — |

## 3. Experimental Grid (60 Paired Cells)

- **Arms (3):** `parallel`, `soa`, `aos`
- **Models (5, matching Crucible 35B across 4 model families):**
  `openai/gpt-6.2-astra`, `anthropic/claude-fable-5.2`, `google/gemini-helium`, `meta/muse-glimmer-1.5`, `anthropic/claude-haiku-5.5`
- **Tasks (4, LPT order; every task builds a recurrence or histogram into a multi-field table in Pass 1 and runs random lookups in Pass 2):**

| Task | Table Shape | Pinned Accord Contract ID (all 3 arms, both ISAs) | Ref x86-64 code (par / soa / aos) | Ref x86-64 proof (par / soa / aos) |
|---|---|---|---|---|
| `tri_prefix` | 16 × `{s, x, r: u32}` (12 B stride) | `wm7rwalqmtrdiacadlvlejwlsn4r3akvbcrfuj3adc3jjlj4os7a` | 229 / 229 / 271 B | 5,546 / 5,582 / 6,235 B |
| `fse_table` | 8 × `{cnt: u8, tag: u8, start: u16}` (4 B mixed stride) | `iqi4sugb4muym6xqpfgtfw2wxc4zqshlqu7eaoyv67j44scj4d3a` | 379 / 379 / 466 B | 5,569 / 5,605 / 6,654 B |
| `zstd_ranks` | 8 × `{cnt, start: u32}` (8 B stride, histogram + prefix) | `vxpgdgepivwy37yhgtfbumvi34j2sncizst3yoe7s6oftrcnfnxa` | 253 / 253 / 273 B | 4,139 / 4,163 / 4,446 B |
| `prefix_pairs` | 16 × `{s, x: u32}` (8 B stride, dual prefix) | `zi5qklbf564owm4jl5stzoxsjvhgaqcoqcbg4zohfd7xl5oujw3a` | 176 / 176 / 194 B | 4,111 / 4,135 / 4,529 B |

**Pre-run reference verification (`--dry-run`):** `24/24` `(task, arm, target)` controls passed cold (`ODE_PROOF_CACHE=0`, `--verifier both`, exact pinned CID match across all 3 arms and both ISAs, `table_used=True`, and `12/12` native x86-64 C/ctypes 32-vector oracles passed).

## 4. Pre-Registered Structural Findings Noted Before Live Run

During reference construction, two structural properties of `[N]Record` lowering surfaced prior to any model call:

1. **In-place data-dependent multi-field mutation (`tab[idx].f := ...`)**: Under `parallel` and `soa`, each field array tracks independent `with [idx: ...]` updates cleanly; under `aos`, a single interleaved array requires an interleaved recursive specification matching the AoS stride.
2. **Recursive `u16` fields in heterogeneous byte-packed AoS**: Splitting a recursive `u16` (`cum_u16`) across two bytes inside an `[S*N]u8` comprehension causes `odeprove` to unfold the recursion rather than keeping the 16-bit value held, whereas `parallel` and `soa` store `[N]u16` whole and verify directly.

## 5. Pre-Registered Decision Rule

- **Keep explicit parallel arrays only (no `[N]Record` lowering in Ode 2.0)** unless an `[N]Record` arm (`soa` or `aos`) demonstrates a clear, consistent win over `parallel` on strict pass rate (`>= +3` net paired passes out of 20 pairs) or meaningfully reduces failed turns (`>= 20%`) without introducing layout surprises or verifier complexity.
- If `soa` or `aos` clears that bar, write a Dual-Wirth-reviewed proposal in `paper/PROPOSALS/` before modifying `lang/`.
- Report all 60 cells, paired contrasts (`parallel` vs. `soa`, `soa` vs. `aos`, `parallel` vs. `aos`), failure-category breakdowns, `table_used` compliance, and reference code/proof/timing comparisons.
