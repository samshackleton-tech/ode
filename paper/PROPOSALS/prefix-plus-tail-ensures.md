# Proposal: Prefix Range Plus Bounded Explicit Tail in `symEnsure`

**Status:** Implemented (surfaced by Crucible 11–12 Step 7/9 post-mortems, cluster `arith_need_entail_463fc73e`).
**Target modules:** `proof-core/Core.lean` (`wroteTailCount`, `wroteHeadCount`, `symEnsureRange`), `proof-core/SoundList.lean` (`symEnsureRange_sound`), `proof-core/ProveMain.lean`, `proof-core/verify2-rs/src/{expr,verify}.rs`, `lang/test_prefix_plus_tail.py`.

## Motivation

In Crucible 11 (`zstd_huffman_literals__gpt-6.2-sol__x86_64__exp_prompt.r5`), a helper certified a 255-byte prefix `[0, 255)` with a `writes out[.. i] = f(...)` loop, then wrote the final summary byte `out[255] := count` after the loop and returned. Both `Core.lean:symEnsure` and `verify2-rs:check_return_body` match `rangeFor s e.value` and immediately demand `rg.lo >= hi` (`255 >= 256`), refusing without inspecting the explicitly recorded post-loop store in `s.wrote` at offset `255`.

Today an author can extend the loop bound to `256` with an `if i == 255` branch inside the loop body, which works at zero Meter 1/2 cost. However, writing a uniform loop over `0..N-1` followed by a fixed-count trailer (`1..8` bytes, e.g. count byte, sentinel, or checksum tag) is idiomatic in codecs and parsers.

## Proposed Semantics

In `symEnsureRange` (when `rg.fromStart` is true and `rg.lo` is known to differ from `hi` by a small constant `k` in `1..64` via `constDiff s.facts (Lin.const hi) rg.lo = some k`):

1. Entail `0 <= rg.lo <= hi` (confirming the prefix range covers `[0, rg.lo)` with `e.value`).
2. Verify each remaining tail offset `rg.lo + j` (`0 <= j < k`) through the existing `filledBytes` byte-by-byte check against `s.wrote` (`wroteAt s.wrote w (rg.lo + j)` equals the `each` body evaluated at `rg.lo + j`).
3. Reject if any tail byte is missing from `s.wrote`, out of range, or differs from the specification element.

Symmetrically, when `rg.fromStart` is false (`writes out[j ..]` filling from the back), allow a constant prefix `0..k` (`1 <= k <= 64`) filled explicitly in `s.wrote` before the suffix loop frontier `rg.lo == k`.

## Soundness and Meter Cost

- **Soundness:** Every byte `i` in `0..hi` is covered either by the existing range soundness lemma (`0 <= i < rg.lo`, preserved because post-loop writes strictly beyond `rg.lo` already pass the `symEnsure` disjointness check in `mem8` store) or by `filledBytes_sound` (`rg.lo <= i < hi`, already Lean-proved). No new axioms or symbolic state fields are required.
- **Meter 1 (Language Report):** Zero grammar additions; zero new syntax.
- **Meter 2 (Verifier size):** ~25 lines in `Core.lean` (+ ~15 lines in `Sound.lean` composing `range_sound` and `filledBytes_sound`) and ~20 lines in `verify2-rs/src/verify.rs`.

## Verification Plan

Before landing, prove both positive and negative dual-ISA tests (`odeverify` + `ode-verify2` agreement):
- Positive: loop over `0..255` with `writes out[.. i] = f(...)` + explicit `out[255] := tail` returns `shown` on `x86_64` and `arm64`.
- Negative: omitting `out[255]`, storing the wrong byte at `out[255]`, or overwriting `out[0]` after the loop is refused by both verifiers.
