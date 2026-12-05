# Pre-Registration: `hl-experienced-v4-chacha20-poly1305-c162`

- **Date (UTC):** 2026-12-05 19:55 UTC
- **Toolchain commit:** `d5b9f0731c4acf1770838ef0e89b645098a5467c` (post Commits 158–162)
- **Suite preset:** `paper/EXPERIMENTS/suites/hl-experienced-v4-chacha20-poly1305-c162.json` (`5yokoeuqcc5ubmd7tr3xo64k6gqkdgafl6mxsplw55kldnou4mnq`)
- **Spend ceiling:** `$4.00` (`max_usd: 4.0`; expected `~$1.80–$2.50`; remaining experiment budget `$124.26`)
- **Baseline comparison:** Exact 4-cell `(openai/gpt-6.2-sol, qwen/qwen4-max) × (x86_64, arm64)` run `hl-experienced-v4-chacha20-poly1305-c156` (`b48aa4ae`), which scored **`0/4`** (with `gpt-6.2-sol` `arm64` proving 100% of helpers by R4 and missing `ODE_PROVE_MAX_FACTS=1600` by `17` facts in R5).

## Hypothesis
Commits 158–162 address the exact blockers observed in `v4-c156`:
1. **Hash-pinned composable contracted libraries + default `std/` store (Commit 158, `8b905af7`):** `std/` (including `std/chacha20.ode` and `std/poly1305.ode`) is searched by default (strictly hash-matched), and `use alias = "<C52>"` supports separately compiled, audited `.o` + `.proof` modules.
2. **Write-only `out` composition in `callB` + `symEnsureBytesW` (Commit 159, `1e6ec8f6`):** Write-only `out: N bytes` callers compose byte-writing `ensures out = f(...)` callees directly in both Lean 4 `odeverify` and Rust `ode-verify2`.
3. **Register & fact-cap ergonomics (Commit 160, `b863274e`):** Disjoint AArch64 caller/leaf register allocation (`2.1`), copy-pastable grouped one-line `stack(<arch>) a, b` plan (`2.2`), and exact `.ode` source-line `at +PC` reporting whenever `ODE_PROVE_MAX_FACTS=1600` triggers (`2.3`).
4. **Synced practitioner Quickstart (Commits 161–162, `0cbf8fb0`, `d5b9f073`):** `docs/QUICKSTART.md` documents the exact `ODE_PROVE_MAX_FACTS=1600` line diagnostic + `join maintains` / phase-helper guidance, grouped `stack(<arch>)`, default `std/` store (`std/chacha20.ode`, `std/poly1305.ode`), and write-only `out` composition.

We test whether these five commits crack the 14th and final frontier task (`chacha20_poly1305`, strict pass rate `> 0/4`) under identical task contract, models, targets, and `experience/v4/` packs.

## Matrix & Protocol
- **Task (1):** `chacha20_poly1305` (exact `paper/EXPERIMENTS/tasks/chacha20_poly1305.json`)
- **Models (2):** `openai/gpt-6.2-sol`, `qwen/qwen4-max`
- **Targets (2):** `x86_64`, `arm64`
- **Cells & trial order:** `4` (`chacha20_poly1305` × `{openai/gpt-6.2-sol, qwen/qwen4-max}` × `{x86_64, arm64}`; `max_rounds = 5`, `opt_rounds = 0`, `api_timeout = 540`, `max_tokens = 65536` per model)
- **Strict pass gate:** `ode pack --c-abi --verifier both` (`odeverify` `shown` + independent Rust `ode-verify2` `shown`) + real-silicon native harness pass (`x86_64` on Linux x86-64, `arm64` on Apple Silicon via `MAP_JIT`). Run `--dry-run` reference control first. No retries, no cell dropping or adding after observing outcomes.

## Pinned 52-char BLAKE3-256 Digests
- `proof-core/.lake/build/bin/odeverify`: `csmbo4tc7z4s7fyz2dp7mlpps75qugyowz7gzuui6psrzhmrvnkq`
- `proof-core/.lake/build/bin/odeprove`: `ex5cixhqh5p6xyr7izxidoxc2oardzw7l6ouqscmgowfih24fwya`
- `proof-core/verify2-rs/target/release/ode-verify2`: `rmezsxnnxmv75izkwbdpzsqbd44e5wu7l3cuvfiyqde5ingtlz3a`
- `docs/QUICKSTART.md`: `jdzkmbvuftxcql4qdrw235xlolgnsvombhvqhb5u3w4atfhaprpa`
- `paper/EXPERIMENTS/run_suite.py`: `7etgokf2hlqqg5m224lkoj437j4vago6nsmbicalmnozudurmtua`
- `paper/EXPERIMENTS/suites/hl-experienced-v4-chacha20-poly1305-c162.json`: `5yokoeuqcc5ubmd7tr3xo64k6gqkdgafl6mxsplw55kldnou4mnq`
- `paper/EXPERIMENTS/experience/v4/gpt-6.2-sol.json`: `pgkugvzp527imdq3nky3exvhknzrrae2r3pvoxmzoxoeazgyz4sa`
- `paper/EXPERIMENTS/experience/v4/qwen4-max.json`: `7hbk3ildtmlygorbkrasib6peiyvjcncd4fd7uikxynxasnanxsq`
