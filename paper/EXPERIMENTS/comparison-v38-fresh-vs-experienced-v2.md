# Experiment C: Paired Fresh Cold-Room Coders vs. Returning Coders (`hl-default-v38-fast` vs. `hl-experienced-v2-fast`)

This report compares two pre-registered 78-cell High-Level Ode suites run **concurrently in parallel** on the exact same frozen commit (`0de00000d9c989f0c4d7c20ece2691cee22889d1`, post-Commits 139–144 including Audit 33 fixes), exact same 13 held-out tasks, exact same 3 models, exact same 2 target architectures (`x86_64` and `arm64`), exact same verifier binaries (`odeverify` and `ode-verify2`), and exact same prover concurrency (`--prover-slots 24` each):

- **Fresh arm (`hl-default-v38-fast`, pre-registration `0de00000`):** each model starts from zero prior Ode experience with only `docs/QUICKSTART.md` and the task contract.
- **Experienced arm (`hl-experienced-v2-fast`, pre-registration `0de00000`):** each model additionally receives *only* its own private self-distilled field notes and 3 verified examples from the strictly disjoint 4-task warmup suite `hl-experienced-warmup-v2` (`utf8_valid`, `der_valid`, `blake3_compress_4way`, `sha512`; `16/24` pass, `16/16` dual-verified + real-silicon native pass, `$5.66` suite + `$0.27` distillation; pre-registration `f3ec1af9`, packs committed at `7e28a3e8`). Zero held-out task names, specs, or solutions appear in any pack (enforced automatically by `run_suite.load_experience_packs`).

Both arms enforce independent dual verification (`odeverify` and `ode-verify2` both returning `shown`) and real-silicon native execution on matching hardware. Every single passing binary across warmup and both paired arms (**`16 + 34 + 45 = 95 / 95`**) passed both verifiers and real-silicon native tests with **zero ARM64 relay drops**.

## Headline Totals

The table below compares top-line totals across all 78 shared cells alongside the earlier `v37` / `v1` baseline runs.

| Metric (78 shared cells) | `v37` Fresh | `v1` Experienced | **`v38` Fresh** | **`v2` Experienced** | **`v38` -> `v2` Delta** |
| --- | ---: | ---: | ---: | ---: | ---: |
| Strict passes (`odeverify` + `ode-verify2`) | 41 / 78 | 42 / 78 | **34 / 78** | **45 / 78** | **+11 (+32.4%)** |
| First-round (`R1`) passes | 6 / 78 | 9 / 78 | **8 / 78** | **12 / 78** | **+4 (+50.0%)** |
| `x86_64` passes (39 cells) | 17 / 39 | 20 / 39 | **17 / 39** | **22 / 39** | **+5 (+29.4%)** |
| `arm64` passes (39 cells) | 24 / 39 | 22 / 39 | **17 / 39** | **23 / 39** | **+6 (+35.3%)** |
| Dual-verified (`ode-verify2`) | 41 / 41 | 42 / 42 | **34 / 34** | **45 / 45** | 100% |
| Live real-silicon native passes | 41 / 41 | 35 / 42* | **34 / 34** | **45 / 45** | **100% (0 relay drops)** |
| Total rounds used | 309 | 288 | **316** | **286** | **-30 (-9.5%)** |
| Total API spend (USD) | $24.55 | $24.14 | **$22.72** | **$23.93** | +$1.21 (+5.3%) |
| API cost per passing cell (USD) | $0.60 | $0.57 | **$0.67** | **$0.53** | **-$0.14 (-20.9%)** |

*In `v1`, 7 passing `arm64` binaries hit transient relay drops during the live run (all 7 passed post-hoc native tests). After relay hardening, `v38` Fresh, `v2` Experienced, and `warmup-v2` recorded **95/95** live real-silicon passes with zero relay drops.

## Per-Model Outcomes

The table below shows warmup performance (`v2`, 8 cells per model) alongside paired Fresh (`v38`) and Experienced (`v2`) outcomes on the 26 held-out cells per model. Every single model gained `+3` to `+4` passing cells with its own private experience pack.

| Model | Warmup `v2` | Fresh `v38` pass | Experienced `v2` pass | `R1` Fresh -> Exp | Avg rounds (passing) | Total rounds | API spend |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `openai/gpt-6.2-astra` | 8 / 8 | 23 / 26 (12/13 tasks) | **26 / 26 (13/13 tasks, 100%)** | 8 -> **8** | 2.39 -> 2.65 | 66 -> 69 | $15.28 -> $15.91 |
| `anthropic/claude-haiku-5.5` | 4 / 8 | 6 / 26 (6/13 tasks) | **10 / 26 (6/13 tasks)** | 0 -> **4** | 3.67 -> **2.30** | 122 -> **103** | $0.67 -> $0.81 |
| `moonshotai/kimi-k3.1-pro` | 4 / 8 | 5 / 26 (4/13 tasks) | **9 / 26 (6/13 tasks)** | 0 -> 0 | 3.80 -> **3.22** | 124 -> **114** | $6.77 -> $7.21 |

`openai/gpt-6.2-astra` with its own 599-word warmup field guide and 3 verified examples achieved **26 / 26 (100.0%)** — solving every single held-out task on both `x86_64` and `arm64`, including `chacha20_poly1305`, `aes128_gcm`, `poly1305_mac`, `aes128_ctr64`, `aes128_encrypt`, `sha256_4way`, and all three verifier kernels.

## Per-Task Paired Matrix

The table below compares pass counts per task (out of 6 cells = 3 models × 2 targets) between the concurrent Fresh and Experienced arms. Across all 78 paired cells, 13 flipped from FAIL to PASS and 2 flipped from PASS to FAIL (net `+11`).

| Task | Fresh `v38` | Experienced `v2` | Delta |
| --- | ---: | ---: | ---: |
| `ebpf` | 2 / 6 | **6 / 6** | **+4** |
| `chacha20_poly1305` | 0 / 6 | **2 / 6** | **+2** |
| `ct_base32_decode` | 3 / 6 | **5 / 6** | **+2** |
| `verifier_x86_decode` | 4 / 6 | **6 / 6** | **+2** |
| `aes128_ctr64` | 2 / 6 | **3 / 6** | **+1** |
| `ct_base64_decode` | 4 / 6 | **5 / 6** | **+1** |
| `poly1305_mac` | 1 / 6 | **2 / 6** | **+1** |
| `aes128_encrypt` | 2 / 6 | 2 / 6 | 0 |
| `aes128_gcm` | 2 / 6 | 2 / 6 | 0 |
| `verifier_arm64_decode` | 3 / 6 | 3 / 6 | 0 |
| `verifier_farkas_arena` | 4 / 6 | 4 / 6 | 0 |
| `aes_sbox16` | 3 / 6 | 2 / 6 | -1 |
| `sha256_4way` | 4 / 6 | 3 / 6 | -1 |

## Failure-Category Shifts & Feature Adoption

The table below groups all failing rounds across the 78 paired cells by root-cause category.

| Failure category | Fresh `v38` | Experienced `v2` | Delta |
| --- | ---: | ---: | ---: |
| `compile_or_parse_error` | 68 | 40 | **-28 (-41.2%)** |
| `reg_alloc_no_free_reg` | 42 | 23 | **-19 (-45.2%)** |
| `arith_need_compare` | 14 | 6 | **-8 (-57.1%)** |
| `prover_fact_cap` | 9 | 3 | **-6 (-66.7%)** |
| `other` | 14 | 11 | -3 |
| `concrete_counterexample` | 21 | 19 | -2 |
| `spec_need_open` | 24 | 23 | -1 |
| `unsupported_spec_or_hl` | 6 | 5 | -1 |
| `place_error` | 1 | 0 | -1 |
| `trace_refusal` | 1 | 0 | -1 |
| `word_vector_rule` | 0 | 1 | +1 |
| `prover_fast_fail` | 1 | 2 | +1 |
| `arith_need_entail` | 71 | 83 | +12 |
| `stack_budget_exceeded` | 10 | 25 | +15 |

New features from Commits 139–142 saw immediate heavy adoption: value-producing comparisons appeared in **70%** (`23/33` sampled) of Fresh passing solutions and **73%** (`33/45`) of Experienced passing solutions; contract `writes <buf>` appeared in **30–33%**; and `where:` variable provenance appeared in **41%** of Fresh and **51%** of Experienced `arith_need_entail` diagnostics.

## Methodology Bugs & Fixable Slowdowns Surfaced

Forensic inspection of the 156 cells surfaced four concrete tool and harness defects to fix next:

1. **Multi-function straight-line `cyc/B` contamination (`run_suite.py:1027`):** When all loops in a multi-function entry kernel are filtered out for `excludes_callees > 0`, `parse_advise_metrics` falls back to `whole_sim / input_bytes_per_call`, which also omits callees. This contaminated 7 Fresh and 10 Experienced cells (including `verifier_x86_decode` reporting `0.0027 cyc/B` on a `0.7 cyc` wrapper over 17 functions, and `aes128_ctr64`/`aes128_gcm`/`poly1305_mac` reporting caller-only `cyc/B`).
2. **Failure misclassifications in `classify_failure` (`run_suite.py:592`):** 15+ failing rounds landed in `other` (`need shift`/`need same`, `a place: a byte of the run is not known written`, `definitions opened one inside another, too many deep`, and calls to spec `def`s).
3. **27-minute / 12-minute tail slowdown from `collect_all=True` (`prove.py:1998`) + unbounded spec unfolding (`Core.lean`):** 154/156 cells finished in **6.4 minutes**, while 2 cells dragged total wall time to **29.8m** (`v38`) and **40.6m** (`v2`). After an early helper failed in ~1s, `prove.py:1998` ran full-effort secondary proving on downstream callers whose `maintains` unfolded 10-round `aes_rounds(..., 1, ...)` symbolically on zero proof items (`1,629.9s` on `aes128_ctr64` R2; `718.1s`, `670.5s`, `601.5s` on `aes128_gcm` R2/R4/R5).
4. **Two Commit 141/142 compiler regressions explaining Fresh `v38` Kimi/Haiku dips:** (a) `inline fn` parameter parsing did not accept `N u32` (`sha256_4way` R2/R3), and (b) the `inline fn` branch/select split guard counted 1-instruction value-producing comparisons `Select(Cmp, 1, 0)` as branch splits, rejecting 11 Fresh rounds on `ct_base32_decode`, `ct_base64_decode`, `ebpf`, and `verifier_x86_decode`.
