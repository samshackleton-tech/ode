# Results: Pre-Registered Cold-Room Suite `hl-default-v28`

- **Pre-registration commit:** `79b25136f9d0289c5d472772f0949b3a54327364`
- **Finished (UTC):** `2026-12-02T16:37:00Z`
- **Strict pass rate:** **156/182** finished cells
- **Independent second verifier (`ode-verify2`):** **156/156** passing cells dual-verified
- **Real-silicon native harness:** **156/156** passing cells executed and passed on matching hardware
- **Dual-verified + native intersection:** **156/182** finished cells
- **Total rounds / API spend:** 544 rounds, **$68.00** USD

## Cell-by-Cell Outcomes

Each row reports one cold-room cell: verdict, rounds used, API cost, compiled code size, `ode-verify2` status, and real-silicon test result.

| Task | Model | Target | Arm | Verdict | Rounds | Initial -> Best `cyc/B` | Unroll (B/it) | Cost (USD) | `ode-verify2` | Native CPU |
| --- | --- | --- | --- | --- | ---: | --- | ---: | ---: | --- | --- |
| `aes_sbox16` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.17 -> **1.17** | 1 B | $0.42 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.00 -> **2.00** | 1 B | $0.50 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.17 -> **1.17** | 1 B | $1.18 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 2.00 -> **2.00** | 1 B | $1.79 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.03 | — | not_run |
| `aes_sbox16` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.04 | — | not_run |
| `aes_sbox16` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.33 -> **2.33** | 1 B | $0.54 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.00 -> **2.00** | 1 B | $0.49 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.16 | — | not_run |
| `aes_sbox16` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.18 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.55 | — | not_run |
| `aes_sbox16` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.44 | — | not_run |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.17 -> **1.17** | 1 B | $0.24 | shown | NATIVE_PASS 320/320 |
| `aes_sbox16` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.00 -> **2.00** | 1 B | $0.30 | shown | NATIVE_PASS 320/320 |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.93 -> **1.93** | 256 B | $0.31 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.85 -> **1.85** | 256 B | $0.31 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.93 -> **1.93** | 256 B | $0.60 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.61 -> **1.61** | 256 B | $0.84 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.92 -> **1.92** | 256 B | $0.01 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | 4.40 -> **4.40** | 256 B | $0.05 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.07 -> **2.07** | 256 B | $0.36 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.61 -> **1.61** | 256 B | $0.45 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.98 -> **1.98** | 256 B | $0.18 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 4.99 -> **4.99** | 256 B | $0.26 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.92 -> **1.92** | 256 B | $0.34 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 1.64 -> **1.64** | 256 B | $0.75 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.93 -> **1.93** | 256 B | $0.24 | shown | NATIVE_PASS 121/121 |
| `blake3_compress_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.91 -> **1.91** | 256 B | $0.33 | shown | NATIVE_PASS 121/121 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 2.02 -> **2.02** | 8 B | $0.52 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.23 -> **0.23** | 104 B | $0.50 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.15 -> **1.15** | 8 B | $0.70 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 8 B | $0.51 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 0.18 -> **0.18** | 112 B | $0.03 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.17 -> **0.17** | 104 B | $0.01 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `google/gemini-4-neon` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $1.51 | — | not_run |
| `ct_base32_decode` | `google/gemini-4-neon` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $0.99 | — | not_run |
| `ct_base32_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.32 -> **0.32** | 48 B | $0.05 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.23 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.29 | — | not_run |
| `ct_base32_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | 0.28 -> **0.28** | 144 B | $0.29 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 1.54 -> **1.54** | 8 B | $0.32 | shown | NATIVE_PASS 370/370 |
| `ct_base32_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 2.00 -> **2.00** | 8 B | $0.33 | shown | NATIVE_PASS 370/370 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.67 -> **2.67** | 4 B | $0.36 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.75 -> **2.75** | 4 B | $0.52 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 4 B | $0.30 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.31 -> **0.31** | 36 B | $0.48 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.08 -> **2.08** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 4 B | $0.01 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 2.46 -> **2.46** | 4 B | $0.84 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 2.25 -> **2.25** | 4 B | $0.50 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.67 -> **2.67** | 4 B | $0.07 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R7, best R7) | 7 | 0.14 -> **0.14** | 140 B | $0.17 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.40 | — | not_run |
| `ct_base64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.46 | — | not_run |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.08 -> **2.08** | 4 B | $0.17 | shown | NATIVE_PASS 333/333 |
| `ct_base64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.75 -> **2.75** | 4 B | $0.21 | shown | NATIVE_PASS 333/333 |
| `der_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.13 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.31 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.78 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.92 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.02 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.02 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.21 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.32 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.07 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (other) | 7 | — | — | $0.23 | — | not_run |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.18 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.15 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.30 | shown | NATIVE_PASS 257/257 |
| `der_valid` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.35 | shown | NATIVE_PASS 257/257 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.20 -> **0.20** | 33 B | $0.16 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.49 -> **0.49** | 81 B | $0.09 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.17 -> **0.17** | 41 B | $0.29 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.49 -> **0.49** | 41 B | $0.35 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R6, best R6) | 6 | 0.17 -> **0.17** | 41 B | $0.03 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 9.00 -> **9.00** | 1 B | $0.02 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R7, best R7) | 7 | 0.10 -> **0.10** | 65 B | $0.67 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 0.48 -> **0.48** | 33 B | $0.51 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.17 -> **0.17** | 41 B | $0.03 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.49 -> **0.49** | 81 B | $0.04 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.17 -> **0.17** | 41 B | $0.14 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.49 -> **0.49** | 65 B | $0.11 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 0.17 -> **0.17** | 41 B | $0.28 | shown | NATIVE_PASS 1342/1342 |
| `dns_qname_valid` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 9.00 -> **9.00** | 1 B | $0.31 | shown | NATIVE_PASS 1342/1342 |
| `ebpf` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 584 B | $0.21 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.38 -> **0.38** | 586 B | $0.86 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.14 -> **0.14** | 155 B | $0.76 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.39 -> **0.39** | 431 B | $0.72 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.05 -> **0.05** | 585 B | $0.01 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $0.05 | — | not_run |
| `ebpf` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.05 -> **0.05** | 458 B | $0.27 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.42 -> **0.42** | 474 B | $0.43 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.20 | — | not_run |
| `ebpf` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_compare) | 7 | — | — | $0.24 | — | not_run |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 0.05 -> **0.05** | 584 B | $0.20 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.41 -> **0.41** | 560 B | $0.22 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.09 -> **0.09** | 283 B | $0.23 | shown | NATIVE_PASS 7/7 |
| `ebpf` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.31 -> **0.31** | 451 B | $0.27 | shown | NATIVE_PASS 7/7 |
| `ipv4_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | — | — | $0.09 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | — | — | $0.26 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.28 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.36 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.01 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.00 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 0.50 -> **0.50** | 4 B | $0.90 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.81 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.83 -> **0.83** | 2 B | $0.04 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 2 B | $0.03 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.00 -> **1.00** | 2 B | $0.18 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.00 -> **1.00** | 4 B | $0.17 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.62 -> **0.62** | 4 B | $0.17 | shown | NATIVE_PASS 607/607 |
| `ipv4_valid` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.75 -> **0.75** | 4 B | $0.22 | shown | NATIVE_PASS 607/607 |
| `sha256_4way` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.02 -> **1.02** | 256 B | $0.42 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (other) | 7 | — | — | $1.38 | — | not_run |
| `sha256_4way` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.32 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 6.11 -> **6.11** | 256 B | $1.62 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.05 -> **1.05** | 256 B | $0.01 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 5.96 -> **5.96** | 256 B | $0.03 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.24 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 0.99 -> **0.99** | 256 B | $0.47 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 1.06 -> **1.06** | 256 B | $0.08 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 4.95 -> **4.95** | 256 B | $0.35 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R7, best R7) | 7 | 1.05 -> **1.05** | 256 B | $0.53 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (concrete_counterexample) | 7 | — | — | $1.21 | — | not_run |
| `sha256_4way` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.02 -> **1.02** | 256 B | $0.20 | shown | NATIVE_PASS 264/264 |
| `sha256_4way` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 4.07 -> **4.07** | 256 B | $0.34 | shown | NATIVE_PASS 264/264 |
| `uleb128_valid` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.60 -> **2.60** | 5 B | $0.05 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 1.25 -> **1.25** | 12 B | $0.08 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 0.39 -> **0.39** | 9 B | $0.28 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 5 B | $0.31 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 1.56 -> **1.56** | 9 B | $0.00 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 1.33 -> **1.33** | 9 B | $0.02 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 5 B | $0.18 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 5 B | $0.29 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 3.10 -> **3.10** | 5 B | $0.05 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.20 -> **2.20** | 5 B | $0.04 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.70 -> **2.70** | 5 B | $0.09 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 5 B | $0.09 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.80 -> **2.80** | 5 B | $0.17 | shown | NATIVE_PASS 792/792 |
| `uleb128_valid` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 5 B | $0.21 | shown | NATIVE_PASS 792/792 |
| `utf16_utf8_len` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.79 -> **2.79** | 4 B | $0.14 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 4 B | $0.10 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.25 -> **2.25** | 4 B | $0.24 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 4 B | $0.30 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.50 -> **2.50** | 4 B | $0.00 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 2.00 -> **2.00** | 4 B | $0.01 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R3, best R3) | 3 | 1.06 -> **1.06** | 8 B | $0.57 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.47 -> **0.47** | 76 B | $0.36 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.50 -> **2.50** | 4 B | $0.03 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R4, best R4) | 4 | 2.00 -> **2.00** | 4 B | $0.08 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R7, best R7) | 7 | 2.62 -> **2.62** | 4 B | $0.38 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.00 -> **2.00** | 4 B | $0.10 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R1, best R1) | 1 | 2.50 -> **2.50** | 4 B | $0.16 | shown | NATIVE_PASS 79/79 |
| `utf16_utf8_len` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R1, best R1) | 1 | 2.25 -> **2.25** | 4 B | $0.20 | shown | NATIVE_PASS 79/79 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R4, best R4) | 4 | 2.00 -> **2.00** | 4 B | $0.58 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `amazon/ergo-1.0` | `x86_64` | `ode` | FAIL (unsupported_spec_or_hl) | 7 | — | — | $1.45 | — | not_run |
| `verifier_arm64_decode` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R2, best R2) | 2 | 2.00 -> **2.00** | 4 B | $1.50 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | 0.13 -> **0.13** | 76 B | $3.06 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | 0.48 -> **0.48** | 52 B | $0.02 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `google/gemini-4-neon` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 7 | — | — | $1.16 | — | not_run |
| `verifier_arm64_decode` | `google/gemini-4-neon` | `x86_64` | `ode` | FAIL (reg_alloc_no_free_reg) | 7 | — | — | $1.55 | — | not_run |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `arm64` | `ode` | PASS (R5, best R5) | 5 | 1.79 -> **1.79** | 4 B | $0.13 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `meta/muse-spark-open` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.19 -> **0.19** | 140 B | $0.16 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | FAIL (unsupported_spec_or_hl) | 7 | — | — | $0.72 | — | not_run |
| `verifier_arm64_decode` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | FAIL (other) | 7 | — | — | $0.55 | — | not_run |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R6, best R6) | 6 | 2.12 -> **2.12** | 4 B | $0.87 | shown | NATIVE_PASS 1426/1426 |
| `verifier_arm64_decode` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R5, best R5) | 5 | 0.09 -> **0.09** | 144 B | $0.84 | shown | NATIVE_PASS 1426/1426 |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.39 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `amazon/ergo-1.0` | `x86_64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.37 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `anthropic/claude-fable-5.2` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.85 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `anthropic/claude-fable-5.2` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $1.47 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `arm64` | `ode` | PASS (R7, best R7) | 7 | — | — | $0.05 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `anthropic/claude-haiku-5.5` | `x86_64` | `ode` | FAIL (prover_fast_fail) | 7 | — | — | $0.07 | — | not_run |
| `verifier_farkas_arena` | `google/gemini-4-neon` | `arm64` | `ode` | PASS (R3, best R3) | 3 | — | — | $0.37 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `google/gemini-4-neon` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.28 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `arm64` | `ode` | FAIL (compile_or_parse_error) | 7 | — | — | $0.22 | — | not_run |
| `verifier_farkas_arena` | `meta/muse-spark-open` | `x86_64` | `ode` | FAIL (arith_need_entail) | 7 | — | — | $0.21 | — | not_run |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `arm64` | `ode` | PASS (R5, best R5) | 5 | — | — | $0.35 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `moonshotai/kimi-k3.1-pro` | `x86_64` | `ode` | PASS (R6, best R6) | 6 | — | — | $0.44 | shown | NATIVE_PASS (105 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `arm64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.33 | shown | NATIVE_PASS (104 tests) |
| `verifier_farkas_arena` | `openai/gpt-6.2-astra` | `x86_64` | `ode` | PASS (R2, best R2) | 2 | — | — | $0.37 | shown | NATIVE_PASS (105 tests) |

## Failing Round Breakdown

Each row counts failing rounds across all cells by root-cause category.

| Failure category | Failing rounds |
| --- | --- |
| `arith_need_entail` | 137 |
| `compile_or_parse_error` | 85 |
| `reg_alloc_no_free_reg` | 44 |
| `other` | 27 |
| `arith_need_compare` | 26 |
| `concrete_counterexample` | 22 |
| `spec_need_open` | 10 |
| `unsupported_spec_or_hl` | 10 |
| `stack_budget_exceeded` | 8 |
| `prover_fast_fail` | 7 |
| `trace_refusal` | 6 |
| `output_token_limit` | 3 |
| `word_vector_rule` | 2 |
| `contract_id_mismatch` | 1 |
