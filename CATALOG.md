# Ode implementation catalog

## Evidence for Ode 2.0

Start with the [worked examples](paper/examples/) and the [Quickstart](docs/QUICKSTART.md).
The [release audit](docs/ODE-FOR-AUDITORS.md) concerns one object, proof, contract ID,
target and calling convention. A result for a different set of artifacts does not transfer.

- The [ustar regular-file header reader](paper/EXPERIMENTS/results-tar-delivery.md)
  returns the size and writes all 256 pathname bytes. Two suppliers on each target
  use the same caller proof. This covers one header profile, not file extraction.
- The [reference tasks](paper/EXPERIMENTS/tasks/) include Zstandard frame decoding,
  Huffman literals and X25519. For X25519, distinguish the [original task and the corrected
  experimental contract](paper/EXPERIMENTS/results-swap-carrier.md). The [complete ladder
  proof](paper/EXPERIMENTS/results-ladder-continuation.md) uses the latter.
- The earlier BLAKE3 measurements are not a release audit of BLAKE3-Servil with Ode 2.0.
  That requires building the current sources and checking each resulting object and proof
  against the intended contract. The standalone verifiers in this tree are Lean and Rust.

## Target inventory and earlier results

The waves and factory scoreboard below are a snapshot at `81da4de`. Their paths, statuses,
measurements and build instructions belong to that revision. In particular, the self-hosting
experiments and earlier BLAKE3 examples are not part of the Ode 2.0 build.

These tables use the following status words:
- **`shown`**: verified from the compiled object bytes (by the Lean 4 verifier `odeverify`, and where noted cross-checked by the standalone Rust verifier `ode-verify2` via `--verifier both`).
- **`legacy-kcheck`**: verified by the older Python verifier in `kcheck/programs/`, not yet migrated to `odeverify`.
- **`spec-ready`**: complete declarative specification exists; implementation pending in the Spec-First AI Factory.
- **`planned`**: target queued for specification and implementation.

---

## Wave 1 — Existing specifications at `81da4de`

Each row below lists one data processor or primitive that already has a complete declarative
specification (either inside this repository, in an open-source Lean 4 repository, or both). Columns
show the existing Ode specification path, any verified open-source Lean 4 specification repository,
and current verification status on x86-64 and AArch64.

| Target | Category | Existing Ode Spec | Open-Source Lean 4 Spec | x86-64 | AArch64 |
|---|---|---|---|---|---|
| **BLAKE3 (full single-threaded hash + incremental + XOF + CT eq)** | Crypto | `kcheck/blake3.spec` + `proof-core/examples/{hashr_fast,hashr_arm64_fast,cv_stack,hasher}/` | `c2sp/BLAKE3` (in-repo) | **`shown`** (dual-verified `both`: 19-fn AVX-512 one-shot + 5-fn `cv_finalize` + `stack 0` `compress_xof` / incremental block compression + `stack 0` `ct_bytes_eq`; 1.29 GiB/s @ 64 B, 16.34 GiB/s @ 256 KiB Zen 5) | **`shown`** (dual-verified `both`: 8-fn NEON + wide4 one-shot + 5-fn `cv_finalize` + `stack 0` `compress_xof` / incremental block compression + `stack 0` `ct_bytes_eq`; 1.18 GiB/s @ 64 B, 2.28 GiB/s @ 4 KiB M6, build machine without timing lock) |
| **Base64 (RFC 4648 strict encode + decode)** | Encoding | `kcheck/programs/base64/base64.spec`, `factory/verified/base64_*` | `predictable-machines/lean4-base64` (MIT: `Encode.lean`, `Decode.lean`) | **`shown`** (`char_val` 1.62x opt, `encode_char`, `valid_quad`) | **`shown`** (`char_val` 1.55x opt, `encode_char`, `valid_quad`) |
| **UTF-8 (RFC 3629 strict validator + code-point counter)** | Encoding | `proof-core/examples/utf8/utf8_unified.ode`, `kcheck/programs/utf8/utf8.spec` | `Proven-Commons/utf` (Apache-2.0: `Utf/Proofs/{Decode,Encode}.lean`) | **`shown`** (full, `stack 0`, 107 insns) | **`shown`** (full, `stack 0`, 87 insns) |
| **Varint / LEB128 (encode + strict decode)** | Wire codec | `kcheck/programs/varint/varint.spec`, `factory/verified/varint_decode_u32_*` | `Lean-zh/protobuf` (MIT) | **`shown`** (encode + canonical `decode_u32`) | **`shown`** (canonical `decode_u32`) |
| **ASCII Decimal integer parser** | Parser | `proof-core/examples/decimal/decimal_unified.ode`, `kcheck/programs/decimal/decimal.spec` | — | **`shown`** (full, `stack 0`, 26 insns) | **`shown`** (full, `stack 0`, 32 insns) |
| **Adler-32 (RFC 1950)** | Checksum | `proof-core/examples/adler32/adler32_unified.ode`, `kcheck/programs/adler32/adler32.spec` | — | **`shown`** (full, `stack 0`, 22 insns) | **`shown`** (full, `stack 0`, 21 insns) |
| **Internet checksum (RFC 1071)** | Checksum | `proof-core/examples/inet/inet_unified.ode`, `kcheck/programs/inet/inet.spec` | — | **`shown`** (full, `stack 0`, `trace depends on n`, 39 insns) | **`shown`** (full, `stack 0`, `trace depends on n`, 31 insns) |
| **Common byte prefix / constant-time byte equality** | Utility | `proof-core/examples/hasher/hash_eq_ct.ode`, `kcheck/programs/common/common.spec`, `proof-core/examples/equal/equal.spec` | — | **`shown`** (`ct_bytes_eq`, `stack 0`, `trace depends on n`, 21 insns) | **`shown`** (`ct_bytes_eq`, `stack 0`, `trace depends on n`, 20 insns) |
| **LZ4 block decompressor + LZ4/Adler frame** | Compression | `proof-core/examples/lz4/lz4_core.ode`, `kcheck/programs/lz4/lz4.spec` | — | **`shown`** (dual-verified `both`: 8 pure HL kernels incl. full multi-seq `lz4_block_decoded_size` + Frame v1.6.4 + 64B SIMD) | **`shown`** (dual-verified `both`: 8 pure HL kernels incl. full multi-seq `lz4_block_decoded_size` + Frame v1.6.4 + 64B SIMD) |
| **Sigil (byte-to-glyph codec)** | Encoding | `proof-core/examples/sigil/sigil_core.ode`, `kcheck/programs/sigil/sigil.spec` | `johnservil/sigil` (Apache-2.0: `lean/Sigil/Spec.lean`) | **`shown`** (dual-verified `both`: 9 pure HL kernels: `letters`, `check_prime`, `marked4`, `encode4_word`, `digit5`, `verify4`, `mul_k32_limb`, 3-byte UTF-8) | **`shown`** (dual-verified `both`: 9 pure HL kernels: `letters`, `check_prime`, `marked4`, `encode4_word`, `digit5`, `verify4`, `mul_k32_limb`, 3-byte UTF-8) |
| **Verifier-in-Ode Stages 1–23 (end-to-end 3-input dual-ISA self-hosting memory-safe + trace-independence ELF64 contract auditor `(binary.o, proof.bin, expected_contract.bin) -> {0, 1}` with TRUE DUAL-ISA SELF-VERIFICATION / BOOTSTRAP: `Arithmetic` + `Core.plain` + `Reader` + raw ASCII `.proof` parser + symbolic-execution verifier + complete 100.00% variable-length x86-64 & full 26-register `x0..x15 | x19..x28` AArch64 self-hosting decoders + looping-CFG/termination + whole-module (`expect[60]==0`) & closed-call-graph self-audit slice (`expect[60]==1`) call-graph, `.rela.text` closure, & ELF64 allowlist + expected contract binding + in-bounds `LDRB_MEM`/`LDR_U32_MEM`/`LDR_U64_MEM` & writable-buffer `STRB_MEM`/`STR_U32_MEM`/`STR_U64_MEM` (zero-offset and displaced `disp in 1..4095/4092/4088` via Farkas bounds) with `brw` permission binding & pairwise disjointness on `CALL`, 32-bit zero-extending `OP_MOV32` (exact & range modes), exact 64-bit constant construction (`OP_MOV64`/`OP_MOVK`), 3-term `OP_LEA_SUM_DISP`, widened 24-slot local stack-frame tracking (`OP_STACK_STR`/`OP_STACK_LDR`, `k in 0..23`) with exact 95-bit rows, per-slot trace policy, `OP_CALL` preservation, `lr_slot` & callee-save non-aliasing, and loop `place` stack-slot joins via `tbuf[td+28]`, sound System V AMD64 (`OP_PUSH_CS`/`OP_POP_CS`, LIFO 6-nibble `cs_stack`) AND sound AAPCS64 (`x19..x28` 21-bit `arm_cs = saved10 | dirty10<<10 | lr_base<<20`, `hi_rows`, canonical callee-save slot protection, `dirty == 0` at `add sp` & `ret`, preservation across `bl`) callee-saved frame tracking via `tbuf[12]`, branchless constant-time `CSEL`/`CMOV` on kept-out-of-trace flags, exact 95-bit `OP_SHL_IMM` (`sh in 1..62`), bitwise/shift/LEA bounds, monotone `trace depends on ...` propagation, and buffer-passing + range-mode internal `CALL` interval containment)** | Self-hosting | `proof-core/examples/verifier/{verifier_hl,verifier_stage3..verifier_stage23,verifier_mini_farkas,verifier_ct_write_subject,verifier_stack_subject,verifier_selfhost_subject21,verifier_selfhost_subject22}.ode`, `arith.spec`, `paper/EXPERIMENTS/tasks/verifier_{arm64,x86}_decode_spec.ode` | `proof-core/Arithmetic.lean`, `Reader.lean`, `Core.lean` | **`shown`** (dual-verified `both`: **Stage 23** [414 fns, 69,722 insns, `zyym2bcz4yblaf3enyrkjh7eb6p5a3wkgal6nxdvjsoud7knjcpq`, **decodes `414/414` fns = `69,722/69,722` insns = `100.00%` of its own x86-64 binary**] composes **Stages 14..22** by BLAKE3 digest and **directly self-verifies real compiled Verifier-in-Ode closures inside `s23_x86_64.o` & `s23_arm64.o` themselves** (`[h3, h4]` `v_elf_text_hdr_ok`, `h339` `v_op_is_a_reg22`, Stage 23's own `h409` `v_expect23_bounds_ok`, Stage 23's own looping `h404` `v_slice_find_sym23`) plus Stage 22 whole-module regression; natively passes 40/40 cases [10 positive + 30 adversarial self-audit mutants] on Linux x86-64) | **`shown`** (dual-verified `both`: **Stage 23** [414 fns, 84,781 words, same `zyym2bcz4yblaf3enyrkjh7eb6p5a3wkgal6nxdvjsoud7knjcpq`, **decodes `414/414` fns = `84,781/84,781` words = `100.00%` of its own AArch64 binary**] compiles from identical portable High-Level Ode source and natively passes all 40/40 live self-verification & mutant cases on Apple Silicon `MAP_JIT`) |

---

## Wave 2 — External Lean 4 Specs Available (Translate to Ode Specs + Factory)

Each row below lists a real-world data processor or cryptographic primitive with an existing
open-source Lean 4 specification we confirmed on GitHub. Columns show the attack surface addressed,
the Lean 4 reference repository and license, and current Ode status.

| Target | Category | Security / Practical Value | Open-Source Lean 4 Reference (License) | Status |
|---|---|---|---|---|
| **PNG chunk parser + CRC-32** | Image / framing | Classic `libpng` bounds and checksum verification | `Proven-Commons/png` (Apache-2.0: `Parse.lean`, `Header.lean`, `Crc32.lean`) | **`shown`** (dual-verified `both`: `png_chunk_next` in `proof-core/examples/net/net_framing.ode`, x86-64 & AArch64) |
| **CRC32C (hardware + software)** | Checksum | Storage and networking integrity | `ryancbuckley/lean-verified-crc32c` (Apache-2.0: `MemcpyCrc32c/`) | **`shown`** (dual-verified `both`: constant-time `stack 0` `trace depends on nothing` 4-way SIMD `crc32_word_4way` & `crc32_byte_4way` in `proof-core/examples/crc_deflate/crc_deflate_core.ode` — bit-exact RFC 3720 Castagnoli `0x82F63B78` & IEEE 802.3 `0xEDB88320` on x86-64 AVX & AArch64 NEON) |
| **ASN.1 / DER TLV + X.509 parser** | Binary wire | Prevents DER length malleability and certificate over-reads | `keithadler/lean-x509` (MIT: `X509/Der.lean`, `Cert.lean`) | **`shown`** (`der_tlv_len`, `der_walk_seq` on x86-64 & AArch64) |
| **ChaCha20 & Poly1305 (RFC 8439)** | Crypto | Constant-time SIMD AEAD cipher | `Egly443/chacha20-poly1305-aarch64-lean` (Apache-2.0) | **`shown`** (dual-verified `both`: pure HL 512-bit AVX-512 & 4-way NEON `chacha20_4way`, variable-length `poly1305_mac`, and composed RFC 8439 §2.8 AEAD `chacha20_poly1305_seal` `ieesgafm626ueshdssk7gob2flkw7agbb6ay3hvfogjbp5ckau4q` across x86-64 & AArch64) |
| **SipHash-2-4 / SipHash-1-3** | Crypto / DoS | Hash-table flooding defense | `8vasu/SipHash` (Apache-2.0: `SipHash.lean` + vectors) | **`shown`** (dual-verified `both`: constant-time portable `siphash24` `xrswjesm6xvo5z3wkwmqhi6pkafoiqgz4bjl2njebvi6i6glhzuq` in `paper/EXPERIMENTS/tasks/siphash24_{spec,reference}.ode`, `0..256` B, 16 B key, `trace depends on mn`, 4 fns / 257 x86-64 & 209 AArch64 insns, `NATIVE_PASS 147/147` incl. all 64 Appendix A vectors on x86-64 & Apple Silicon) |
| **QOI (Quite OK Image) decoder** | Image codec | Fast one-page lossless image codec | `zyansheep/qoi-zig-lean` (Lean 4 spec + Zig comparison) | **`shown`** (dual-verified `both`: `qoi_header_valid`, `qoi_color_hash`, `qoi_op_next` in `proof-core/examples/codecs/qoi_bech32_bz2.ode`, x86-64 & AArch64) |
| **Zstandard (RFC 8878) decompressor** | Compression | Major production compression format (FSE, Huffman, sequences) | `kim-em/lean-zstd` (Apache-2.0: `Zstd/Spec/{Base,BlockLoop,Complete}.lean`) | **`shown`** (dual-verified `both`: full end-to-end 6-module pure HL Ode RFC 8878 decompressor `zstd_decompress` `zusxojtw5wss4wx2jz3iyj46rcg2yhdcudcpxqrehnybsw2qruza` in `proof-core/examples/zstd/{zstd_xxh64,zstd_bits,zstd_fse,zstd_huff,zstd_seq,zstd_decompress}.ode` — 120 fns, 11,903 x86-64 / 12,370 AArch64 insns, 46,021 / 50,220 B 100% `.text` coverage, 0 hooks, 0 undefs; `NATIVE_PASS 163/163` incl. real `compression.zstd` levels 1..19 & 14 corrupt frames on Linux x86-64 and Apple Silicon `MAP_JIT`; plus Crucible tasks `zstd_frame_decode`, `zstd_compressed_block`, and `zstd_huffman_literals` `piqtpnmnala7k6cp4xutzxfuehykjryxhogi75fqabktoo3cpkiq` [57 fns, 5,319 x86-64 / 5,021 AArch64 insns, Direct & FSE weights, 1-stream & 4-stream, `NATIVE_PASS 56/56` vs `/usr/bin/zstd` v1.5.7 on both silicons]; plus 8 core kernels in `zstd_core.ode`) |
| **CBOR framing & canonical ints** | Binary wire | Strict binary serialization for WebAuthn / COSE | `paulbutcher/lean-cbor` (Apache-2.0) | **`shown`** (dual-verified `both`: 5-fn pure HL call graph in `proof-core/examples/cbor/cbor_canon.ode`, RFC 8949 §4.2.1 deterministic encoding, x86-64 & AArch64) |
| **DNS wire-name decoder (RFC 1035)** | Network parser | Compression-pointer loop and bounds safety | `BasisResearch/VeriDNS` | **`shown`** (dual-verified `both`: 5 pure HL kernels in `proof-core/examples/dns/dns_wire.ode`, incl. acyclic pointer expansion & multi-fn RR parser, x86-64 & AArch64) |
| **SHA-256 (FIPS 180-4) & RSA** | Crypto | Pure `Nat` + `List Nat` spec (immediate `lean2ode` fit); plus `UInt32` reference | `keithadler/lean-x509` (`X509/Sha256.lean`, `Rsa.lean`, MIT); `SentinelOps-CI/lean-toolchain` (`SHA256.lean`, `HMAC.lean`, MIT) | **`shown`** (`sha256_big_sigma_4x` AVX & NEON) |
| **CRC-32, LZ77, Huffman & DEFLATE** | Compression / checksum | Hardware `pclmulqdq`/`crc32x` SIMD target scaling up to full DEFLATE | `kim-em/lean-zip` (Apache-2.0: `Zip/Spec/Crc32.lean`, `LZ77.lean`, DEFLATE); `cla7aye15I4nd/zlib-lean` (`ZlibF/Spec/`) | **`shown`** (dual-verified `both`: 7 portable HL kernels / 16 fns in `proof-core/examples/crc_deflate/crc_deflate_core.ode` — 4-way constant-time SIMD IEEE CRC-32 / CRC-32C, RFC 1951 stored-block `LEN`/`NLEN`, length/distance tables, LZ77 back-ref & zip-bomb bounds verifier, and RFC 1952 GZIP header validator; 99 native checks incl. `zlib.crc32` & `gzip.compress` OK in 0.003 ms x86-64 / 0.013 ms Apple Silicon) |
| **HPACK prefix integers & Huffman (HTTP/2 RFC 7541)** | Network codec | Hot path in HTTP/2 proxies and servers | `Proven-Commons/hpack` (Apache-2.0: `Spec/Defs.lean`) | **`shown`** (dual-verified `both`: `hpack_int_decode` in `proof-core/examples/net/net_framing.ode`, x86-64 & AArch64) |
| **Bech32 / Bech32m checksum (BIP 173/350)** | Encoding / checksum | Pure `polymod` / `hrpExpand` for keys and addresses | `Proven-Commons/bech32` (Apache-2.0: `Spec/Defs.lean`) | **`shown`** (dual-verified `both`: `bech32_hrp_valid`, `bech32_char_val` in `proof-core/examples/codecs/qoi_bech32_bz2.ode`, x86-64 & AArch64) |
| **AES S-Box & GF(2^m) bit-sliced circuits** | Crypto / erasure coding | Constant-time bitsliced AES and GF(2^8) Reed-Solomon | `Swapnil-jain/gf2m-circuits` (Apache-2.0: `sbox/lean/Sbox106.lean`) | **`shown`** (dual-verified `both`: constant-time table-free `aes_sbox16` `oibdhx7go7ny7toxk3elnvhm644j6desox4vm7wdioep2qtpo2oa`, `NATIVE_PASS 320/320` on x86-64 & AArch64) |
| **BLAKE2b/2s, SHA-2, Keccak-p[1600]/SHA-3, Poseidon/Poseidon2** | Crypto / ZK | Zero-monad `Reference.lean` hash suite | `Verified-zkEVM/hash-specs` (Apache-2.0, 108 files); `NethermindEth/poseidon2-fv` (BabyBear width-16) | `planned` |
| **Brotli decompressor (RFC 7932)** | Compression | Prefix codes, headers, and sliding-window decompression | `therealmarrakesh/formal-brotli` (`Brotli/Spec/`) | **`shown`** (dual-verified `both`: 9 pure HL core kernels in `proof-core/examples/brotli/brotli_core.ode`, x86-64 & AArch64) |
| **Additional wire & text codecs (`Proven-Commons`)** | Parsers / codecs | SQLite page/record reader, MessagePack, tar, protobuf, Punycode, TLS 1.3 ClientHello, WebSocket, JSON, CSV, UUID, IP, bencode | `Proven-Commons/*` (Apache-2.0, standalone spec repos) | `planned` |

### Verified Garbage (`pyca/verified-garbage`) — Complete Lean 4 Crypto Spec Corpus

Each row below lists a cryptographic algorithm or constant-time primitive from [`pyca/verified-garbage`](https://github.com/pyca/verified-garbage) (dual-licensed Apache-2.0 OR BSD-3-Clause) that ships with a standalone Lean 4 specification under `lean/VerifiedGarbage/Spec/` (284 files total, covering the `pyca/cryptography` algorithm surface). Columns show the algorithm family and exact variants/modes, category, Lean 4 spec file(s) relative to `lean/VerifiedGarbage/Spec/`, and current Ode status.

| Algorithm & Variants / Modes | Category | `pyca/verified-garbage` Lean 4 Spec (`lean/VerifiedGarbage/Spec/`) | Status |
|---|---|---|---|
| **BLAKE2b & BLAKE2s** (RFC 7693) | Hash | `Blake2.lean`, `Blake2/Contract.lean` | `planned` |
| **MD5** (RFC 1321) | Hash | `Md5.lean`, `Md5/Contract.lean` | `planned` |
| **SHA-1** (FIPS 180-4) | Hash | `Sha1.lean`, `Sha1/Contract.lean` | `planned` |
| **SHA-224 & SHA-256** (FIPS 180-4) | Hash | `Sha256.lean`, `Sha256/Contract.lean` | **`shown`** (partial: `sha256_big_sigma_4x` & 4-way SIMD `sha256_4way` compression; full streaming SHA-224/256 `planned`) |
| **SHA-384, SHA-512, SHA-512/224 & SHA-512/256** (FIPS 180-4) | Hash | `Sha512.lean`, `Sha512/Contract.lean` | **`shown`** (dual-verified `both`: constant-time variable-length `0..1024` B FIPS 180-4 `sha512_hash` `kkbh2tbjil6zucsdb5h7i3lv2jeyi5i3obinmcu46urupgot2h7a`, `trace depends on mn`, 22 fns / 1,013 x86-64 & 1,185 AArch64 insns, `NATIVE_PASS 42/42` + `HASHLIB_SHA512_PASS 120/120` on both silicons + `OPENSSL_SHA512_PASS 120/120` & UBSan on Linux x86-64; SHA-384 / SHA-512/224 / SHA-512/256 `planned`) |
| **SHA3-224, SHA3-256, SHA3-384, SHA3-512, SHAKE128 & SHAKE256** (FIPS 202) | Hash / XOF | `Sha3.lean`, `Sha3/{Contract,Instances,Length}.lean` | `planned` |
| **SM3** (GB/T 32905) | Hash | `Sm3.lean`, `Sm3/Contract.lean` | `planned` |
| **AES-CMAC** (128-, 192-, 256-bit keys; RFC 4493) | MAC | `Cmac.lean`, `Cmac/Contract.lean` | `planned` |
| **3DES-CMAC** (two- and three-key TDEA) | MAC | `Cmac.lean`, `Cmac/TripleDesContract.lean` | `planned` |
| **HMAC** (MD5, SHA-1, SHA-224, SHA-256, SHA-384, SHA-512/224, SHA-512/256, SHA-512; RFC 2104 / 4231) | MAC | `Hmac.lean`, `Hmac/Generic.lean` | `planned` |
| **Poly1305** (RFC 8439) | MAC | `Poly1305.lean`, `Poly1305/Contract.lean` | **`shown`** (dual-verified `both`: constant-time table-free variable-length `0..256` B `poly1305_mac` `zr4nje3clq3bhsm5sr74zh5hnhbpifsoiunvtachxo7amiinwhkq`, 3-limb 44+44+42-bit arithmetic `mod 2^130 - 5`, `NATIVE_PASS 69/69` incl. RFC 8439 §2.5.2, App. A.3 & exact `p=2^130-5` boundary on x86-64 & AArch64) |
| **AES** (128/192/256-bit: ECB, CBC, CFB128, CFB8, CTR, OFB) & **XTS-AES** (256/384/512-bit; FIPS 197, SP 800-38A/E) | Block cipher | `Aes.lean`, `AesEcb/`, `Cbc.lean`, `Cfb.lean`, `Cfb8.lean`, `Ctr.lean`, `Ofb.lean`, `Xts.lean` | **`shown`** (partial, dual-verified `both`: constant-time table-free FIPS 197 `aes128_encrypt` `ne7wrwn5nsub7xjm6nvutp3jrwb6x5u3p343rwmtr7mci4ux2byq` `NATIVE_PASS 68/68` and SP 800-38A `aes128_ctr64` `lmb4wi67pavbdlfp4buoulzluadwnysckpcjd33cozxr6fea2v6a` `NATIVE_PASS 36/36` on x86-64 & AArch64; AES-192/256 & CBC/XTS `planned`) |
| **3DES / TDEA** (ECB, CBC, CFB64, CFB8, OFB) | Block cipher | `TripleDes.lean`, `TripleDes/{Cbc,Cfb,Cfb8,CfbFinal,Contract,Ofb,OfbFinal}.lean` | `planned` |
| **Blowfish** (ECB, CBC, CFB64, OFB) | Block cipher | `Blowfish.lean`, `Blowfish/{Cbc,Cfb,CfbFinal,Contract,Ofb,OfbFinal}.lean` | `planned` |
| **Camellia** (128/192/256-bit: ECB, CBC, CFB128, CTR, OFB; RFC 3713) | Block cipher | `Camellia.lean`, `Camellia/{Cbc,Cfb,CfbFinal,Contract,Ctr,CtrFinal,Ofb,OfbFinal}.lean` | `planned` |
| **CAST5 / CAST-128** (40–128-bit: ECB, CBC, CFB64, OFB; RFC 2144) | Block cipher | `Cast5.lean`, `Cast5/{Cbc,Cfb,CfbFinal,Contract,Ofb,OfbFinal}.lean` | `planned` |
| **ChaCha20** (RFC 8439) | Stream cipher | `ChaCha20.lean`, `ChaCha20/Contract.lean` | **`shown`** (core block & 4/16-way SIMD kernels; streaming cipher wrapper `planned`) |
| **IDEA** (ECB, CBC, CFB64, OFB) | Block cipher | `Idea.lean`, `Idea/{Cbc,Cfb,CfbFinal,Contract,Ofb,OfbFinal}.lean` | `planned` |
| **RC2-CBC** (RFC 2268) | Block cipher | `Rc2.lean`, `Rc2/Contract.lean` | `planned` |
| **RC4** | Stream cipher | `Rc4.lean`, `Rc4/Contract.lean` | `planned` |
| **SEED** (ECB, CBC, CFB128, OFB; RFC 4269) | Block cipher | `Seed.lean`, `Seed/{Cbc,Cfb,CfbFinal,Contract,Ofb,OfbFinal}.lean` | `planned` |
| **SM4** (ECB, CBC, CFB128, CTR, OFB; RFC 8998) | Block cipher | `Sm4.lean`, `Sm4/{Cbc,Cfb,CfbFinal,Contract,Ctr,CtrFinal,Ofb,OfbFinal}.lean` | `planned` |
| **AES-CCM** (128/192/256-bit; RFC 3610) | AEAD | `Ccm.lean`, `Ccm/Contract.lean` | `planned` |
| **AES-GCM** (128/192/256-bit; SP 800-38D) | AEAD | `Gcm.lean`, `Gcm/{Bitsliced,Contiguous,Contract,OutOfPlace,Precomputed,Prepared}.lean` | **`shown`** (partial, dual-verified `both`: constant-time table-free SP 800-38D `aes128_gcm` `ihr4vvkqncv7x2fagbzncqnvicwk3tog3iaglkxibju2g4jj5n6a`, 16B AAD + 32B PT -> 32B CT + 16B GMAC tag, on-the-fly KeyExpansion + GCTR + GF(2^128) GHASH, `NATIVE_PASS 39/39` on x86-64 & AArch64; AES-192/256 & variable-length streaming `planned`) |
| **AES-GCM-SIV** (128/256-bit; RFC 8452) | AEAD | `GcmSiv.lean`, `GcmSiv/Contract.lean` | `planned` |
| **AES-OCB3** (128/192/256-bit; RFC 7253) | AEAD | `Ocb.lean`, `Ocb/Contract.lean` | `planned` |
| **AES-SIV** (256/384/512-bit; RFC 5297) | AEAD | `Siv.lean`, `Siv/Contract.lean` | `planned` |
| **ChaCha20-Poly1305** (RFC 8439) | AEAD | `ChaCha20Poly1305.lean`, `ChaCha20Poly1305/{Contract,OutOfPlace}.lean` | **`shown`** (dual-verified `both`: portable table-free RFC 8439 §2.8 `chacha20_poly1305_seal` `ieesgafm626ueshdssk7gob2flkw7agbb6ay3hvfogjbp5ckau4q`, 52 fns composing 20-round ChaCha20 + content-addressed `poly1305_mac_reference.ode`, `0..48` B AAD + `0..192` B PT, `trace depends on mn, an, knn`, `NATIVE_PASS 54/54` incl. RFC 8439 §2.8.2 Sunscreen & 50/50 OpenSSL cross-check on x86-64 & AArch64; arbitrary-length streaming `planned`) |
| **SM4-GCM** (RFC 8998) | AEAD | `Sm4/Gcm.lean`, `Sm4/Gcm/Contract.lean` | `planned` |
| **Argon2d, Argon2i & Argon2id** (RFC 9106) | KDF | `Argon2.lean`, `Argon2/Contract.lean` | `planned` |
| **HKDF** (RFC 5869) | KDF | `Hkdf.lean`, `Hkdf/Table.lean` | `planned` |
| **PBKDF2-HMAC** (MD5, SHA-1, SHA-224, SHA-256, SHA-384, SHA-512/224, SHA-512/256, SHA-512; RFC 2898) | KDF | `Pbkdf2.lean`, `Pbkdf2/Generic.lean` | `planned` |
| **scrypt** (RFC 7914) | KDF | `Scrypt.lean`, `Scrypt/Contract.lean` | `planned` |
| **MGF1** (RFC 8017 Appendix B.2.1) | Mask gen | `Mgf1.lean` | `planned` |
| **ML-KEM-768 & ML-KEM-1024** (FIPS 203) | Post-quantum KEM | `MlKem.lean`, `MlKem/{Contract,Contract1024,EncapsH,KeyGenH}.lean` | **`shown`** (partial, dual-verified `both`: constant-time portable FIPS 203 polynomial ring engine over $R_q = \mathbb{Z}_{3329}[X]/(X^{256}+1)$ in `paper/EXPERIMENTS/tasks/mlkem_ntt_{spec,reference}.ode` — `mlkem_ntt` `heejsulqxiddsreh35ioqc47u57qjhd7xtxpoapjwczzf3cgr52q` [Alg. 9 / Eq. 4.9, 243 x86-64 & 231 AArch64 insns], `mlkem_basemul` `z6gcalsiykh4xkl3l2sk25w324rd6vk2w2ubog7nyswrveacbxsq` [Alg. 11–12, 303 & 282 insns], `mlkem_intt` `7aagt4coipwuc3wawevy6j62jbr734aqek6s6ys3wzu6ksoqduua` [Alg. 10 / Eq. 4.10, 360 & 326 insns], and `mlkem_poly_mul` `ekqgsdalzr34kswkrd5yurxeegsrqlunjpz66rirxhnspbh5nija` [direct negacyclic product, 206 & 207 insns] with identical contract IDs on x86-64 & AArch64, `NATIVE_PASS 30/30` + `RING_PASS 26/26` confirming the FIPS 203 NTT Convolution Theorem, Alg. 9/10/12 oracles & non-canonical 12-bit edge cases on x86-64 UBSan & Apple Silicon `MAP_JIT`; SHAKE/K-PKE/ML-KEM encapsulation wrapper `planned`) |
| **ML-DSA-44, ML-DSA-65 & ML-DSA-87** (FIPS 204) | Post-quantum signature | `MlDsa.lean`, `MlDsa/{CachedVerify,Contract,KeyGenTr,PkTr,PreparedKey}.lean` | `planned` |
| **SEC 1 EC point compression & EC key pairs** (P-192/224/256/384/521, secp256k1, brainpoolP224r1/256r1/320r1/384r1/512r1) | EC encoding | `Weierstrass.lean`, `EcKey.lean`, `EcKey/{Compressed,Generic,P*,Secp256k1,BrainpoolP*}.lean` | `planned` |
| **ECDH** (P-192, P-224, P-256, P-384, P-521, secp256k1, brainpoolP224r1, brainpoolP256r1, brainpoolP320r1, brainpoolP384r1, brainpoolP512r1) | Key agreement | `Ecdh.lean`, `Ecdh/{Generic,P*,Secp256k1,BrainpoolP*}.lean`, `{P192,P224,P256,P384,P521,Secp256k1,BrainpoolP*}.lean` | `planned` |
| **Finite-field Diffie-Hellman (FFDH)** (RFC 7919; key & parameter generation) | Key agreement | `Ffdh.lean`, `Ffdh/{Contract,Generation,KeyGeneration,...}.lean` (15 files) | `planned` |
| **X25519** (RFC 7748) | Key agreement | `X25519.lean`, `X25519/Contract.lean` | **`shown`** (dual-verified `both`: portable constant-time RFC 7748 §5 `x25519_scalarmult` `nmkgiu2lasplc7ef2l545emhcen6qejkku4zbm4phzh32wweto5q` in `paper/EXPERIMENTS/tasks/x25519_{spec,reference}.ode`, 40 fns / 3,200 x86-64 & 3,142 AArch64 insns, 5x51-bit carry-folding arithmetic `mod 2^255 - 19`, 255-step Montgomery ladder + Fermat inversion `z^(2^255 - 21)`, `trace depends on sn, un`, `NATIVE_PASS 26/26` incl. RFC 7748 §5.2/§6.1 vectors, clamp invariance & non-canonical `u=p,p+9`/bit-255 edge cases on x86-64 & Apple Silicon + `25/25` OpenSSL `EVP_PKEY_X25519` cross-check) |
| **X448** (RFC 7748) | Key agreement | `X448.lean`, `X448/Contract.lean` | `planned` |
| **ECDSA** (incl. RFC 6979; P-192, P-224, P-256, P-384, P-521, secp256k1, brainpoolP224r1/256r1/320r1/384r1/512r1) | Signature | `Ecdsa.lean`, `Ecdsa/{Generic,P*,Secp256k1,BrainpoolP*,Rfc6979*}.lean` (29 files) | `planned` |
| **Ed25519** (RFC 8032) | Signature | `Ed25519.lean`, `Ed25519/{Contract,ExpandedSign,KeyPair}.lean` | `planned` |
| **Ed448** (RFC 8032) | Signature | `Ed448.lean`, `Ed448/Contract.lean` | `planned` |
| **DSA** (sign/verify, key generation, domain parameter generation; FIPS 186-4) | Signature | `Dsa.lean`, `Dsa/{Derive,DomainChecked,Generate,ParameterSearch,SignVerify,...}.lean` (11 files) | `planned` |
| **RSA core & key generation** (FIPS 186-5 / PKCS #1 v2.2) | Asymmetric | `Rsa.lean`, `Rsa/{Contract,FixedBaseComb,PrivatePrecompute,RecoverDet}.lean`, `RsaKeyGen.lean`, `RsaKeyGen/*.lean` | `planned` |
| **RSAES-OAEP** (RFC 8017) | Asymmetric encryption | `RsaOaep.lean`, `RsaOaep/{Contract,MdTables}.lean` | `planned` |
| **RSASSA-PSS** (RFC 8017) | Signature | `RsaPss.lean`, `RsaPss/{Contract,MdTable}.lean` | `planned` |
| **RSAES-PKCS1-v1_5** (implicit rejection; RFC 8017) | Asymmetric encryption | `RsaPkcs1Enc.lean`, `RsaPkcs1Enc/{Contract,Random}.lean` | `planned` |
| **RSASSA-PKCS1-v1_5** (RFC 8017) | Signature | `RsaPkcs1Sig.lean`, `RsaPkcs1Sig/{Contract,Precomputed}.lean` | `planned` |
| **Constant-time byte equality** | Crypto utility | `Ct.lean`, `Ct/Contract.lean` | **`shown`** (`ct_bytes_eq`, `stack 0`, `trace depends on n`, x86-64 & AArch64) |
| **Memory zeroization** | Hardening utility | `Zeroize.lean`, `Zeroize/Contract.lean` | `planned` |
| **Hardware data-independent timing control (DIT / MCDT)** | Hardening utility | `Dit.lean`, `Mcdt.lean` | `planned` |

**Lean 4 spec watch-outs:**
- Several strong Lean 4 crypto/algorithm repos use imperative `Id.run do` / `let mut` / `for` loops or Aeneas `Result` monads (`CrocSwap/FIPS203-lean` ML-KEM, `leanprover/hex-poly-fast` NTT/Karatsuba, `zksecurity/just-lean` driftsort, `ayhon/sha3.lean`, `Beneficial-AI-Foundation/curve25519-dalek-lean-verify`, `pandaman64/lean-regex`). Extending `lean2ode` to lower bounded `Id.run do` loops would open this whole group.
- Skip `proofbundle/lean-*` (`lean-sha-256`, `lean-blake2b-512`, etc.): those repositories are 13-line empty string-stub scaffolds, not specifications.

---

## Wave 3 — Additional High-Value Data Processors & Primitives

Each row below lists a high-value data processor or constant-time utility queued for declarative
Ode specification once Wave 1 and Wave 2 patterns are proven in the Spec-First AI Factory.

| Target | Category | Why It Matters | Status |
|---|---|---|---|
| **Strict Hex encoder & decoder** | Encoding | Canonical RFC 4648 two-char hex decode & zero-branch encode | **`shown`** (`hex_decode_byte` x86-64 & AArch64) |
| **Constant-time byte equality & conditional select** | Crypto utility | Core building blocks (`trace depends on len` / nothing) | **`shown`** (`ct_bytes_eq` x86-64 & AArch64, `stack 0`, `trace depends on n`) |
| **URL percent-decoder & JSON string unescaper** | Text parser | Frequent parser-differential and smuggling vulnerabilities | **`shown`** (dual-verified `both`: 4 portable HL kernels / 10 fns in `proof-core/examples/codecs/url_json_codec.ode` — strict RFC 3986 percent-encoding validator & streaming decode comparator plus strict RFC 8259 §7 JSON string validator & UTF-8 unescaper with 1/2/3/4-byte `\uXXXX` and UTF-16 surrogate-pair enforcement, identical contract IDs on x86-64 & AArch64; 94 native checks OK in 0.005 ms x86-64 / 0.011 ms Apple Silicon) |
| **HTTP/1.1 chunk-size & header-line parser** | Network parser | Request-smuggling defense | **`shown`** (dual-verified `both`: `http_chunk_next` in `proof-core/examples/net/net_framing.ode`, x86-64 & AArch64) |
| **TLS record header & bounds validator** | Network parser | Heartbleed-class bounds guarantee | **`shown`** (dual-verified `both`: `tls_record_next`, `tls_heartbeat_ok`, `tls_handshake_next` in `proof-core/examples/net/net_framing.ode`, x86-64 & AArch64) |
| **SHA-256 / SHA-512 compression** | Crypto | Primitives left hooked in prior whole-library verifications | **`shown`** (`sha256_big_sigma_4x` AVX & NEON) |
| **bzip2 decompressor (`mibz2`)** | Compression | BWT, move-to-front, Huffman, and RLE decompression ([`mibz2` blog](https://lmmx.github.io/mibz2/blog/)) | **`shown`** (dual-verified `both`: `bz2_stream_hdr`, `bz2_block_magic`, `bz2_rle1_decoded_len` in `proof-core/examples/codecs/qoi_bech32_bz2.ode`, x86-64 & AArch64) |
| **Non-crypto SIMD showcases** | Hashing / bitsets / text | `xxHash3` / `XXH64`, Roaring Bitmaps (popcnt/intersection), Reed-Solomon GF(2^8)/GF(2^16), UTF-8 <-> UTF-16 (`simdutf`), `simdjson` Stage 1 bitmask indexing | `planned` |

### Non-Lean Declarative Spec Sources

Each row below names an external specification corpus written in a declarative language other than Lean 4 that maps cleanly to Ode contracts.

| Corpus | Language | Notable Targets |
|---|---|---|
| [`GaloisInc/cryptol-specs`](https://github.com/GaloisInc/cryptol-specs) (BSD-3-Clause) | Cryptol | AES-128/192/256 + GCM/GHASH (CLMUL), SHA-2/3, BLAKE2b/2s, Threefish, HMAC/HKDF |
| [`hacl-star/hacl-star`](https://github.com/hacl-star/hacl-star) `specs/` (Apache-2.0) | F* | Curve25519, Ed25519, P-256, Poly1305, ChaCha20, AES-GCM, SHA-2/3, BLAKE2, HPKE |
| [`hacspec/hacspec`](https://github.com/hacspec/hacspec) / [`celabshq/libcrux`](https://github.com/celabshq/libcrux) | Hacspec (pure Rust subset) | ML-KEM (FIPS 203), ML-DSA (FIPS 204), Curve25519, BLS12-381, AES-GCM, HPKE |
| [`mit-plv/fiat-crypto`](https://github.com/mit-plv/fiat-crypto) | Coq / Rocq | Finite-field and modular arithmetic (Curve25519, P-256, secp256k1, BLS12-381, Poly1305) |
| [`formosa-crypto/formosa-libjade`](https://github.com/formosa-crypto/formosa-libjade) | Jasmin / EasyCrypt | ML-KEM, SHA-3/Keccak, ChaCha20-Poly1305, X25519, BLAKE2, Ascon |
| [`project-everest/everparse`](https://github.com/project-everest/everparse) (Apache-2.0) | 3D / EverParse | Zero-copy binary validators for TLS 1.3, QUIC, ELF, ASN.1, IPv4/TCP, Bitcoin, PNG |
| Standard executable specs | Python / Isabelle | Ethereum `consensus-specs` (SSZ, KZG), NIST SP 800-232 Ascon, `C2SP/C2SP`, Isabelle/HOL AFP |

---

## Wave 4 — Pure-Computation Interpreters & Virtual Machines

Each row below lists a pure-computation interpreter or virtual machine: a function that takes a bytecode program, an input buffer, a caller-supplied workspace, and a step budget, and runs without system calls, threads, or heap allocation. Bounds safety, termination under the step budget, and exact opcode semantics all fit Ode's contract model.

| Target | Category | Why It Matters | Status |
|---|---|---|---|
| **eBPF / cBPF interpreter & bytecode verifier** | Systems VM | Fixed-width register VM with bounded jumps and explicit memory-region checks; high-value attack surface in kernels and sandboxes | **`shown`** (RFC 9669 eBPF core VM on x86-64 & AArch64: 11 opcodes, 6 fns, 209 x86-64 / 192 arm64 insns, `qlwaeo77ybph4b6zqshpx2k4hheyorgdhcmieq2tljuowzsjfwva`; `examples/ebpf/`) |
| **WebAssembly (Wasm) core interpreter** | Portable VM | Pure numeric and linear-memory execution step over a caller-supplied memory slice, with no host imports | **`shown`** (dual-verified `both`: 6 pure HL kernels in `proof-core/examples/wasm/wasm_core.ode` — Wasm 2.0 binary module validator + 17-opcode bounded stack-machine interpreter on x86-64 & AArch64) |
| **Regex VM (Thompson NFA / PikeVM)** | Text engine | Linear-time regular-expression matching with proved buffer bounds and no catastrophic backtracking | **`shown`** (dual-verified `both`: 5 portable HL kernels / 9 fns in `proof-core/examples/regex/regex_vm.ode` — 7-opcode NFA validator, epsilon-closure step, character-consumption step, constant-time fixed-point equality, and accepting-state check with identical contract IDs on x86-64 & AArch64; executes 6 NFAs / 42 matches incl. epsilon cycles and 76-state ReDoS `(a?){25}a{25}` natively in 4.1 ms x86-64 / 14.2 ms Apple Silicon) |
| **Small stack & register VMs** | Scripting / query | Bitcoin Script, Forth inner interpreter, SQLite VDBE expression evaluator, or a small Scheme bytecode VM | **`shown`** (dual-verified `both`: 3 portable HL kernels / 10 fns in `proof-core/examples/forth/stack_vm.ode` — 26-opcode Bitcoin-Script / Forth static validator, bounded-fuel stack evaluator with nested `OP_IF`/`OP_ELSE`/`OP_ENDIF` skipping, and `script_check_spend` predicate with identical contract IDs on x86-64 & AArch64; 29 scripts / 87 native checks OK in 0.010 ms x86-64 / 0.031 ms Apple Silicon) |

---

## Factory scoreboard at `81da4de`

Each row records a verified artifact produced by the Spec-First AI Factory (or by hand), listing the
target architecture, producing model (and winning turn) or author, winning-run API spend, instruction
count, code size in bytes, proof size in bytes, and Lean 4 `odeverify` check time. Every Factory
artifact below (38/38) is stored in `factory/verified/`, re-verified standalone from its `.ode` source
by `odeverify`, audited for AAPCS64 `v8..v15` preservation on AArch64, and executed on real x86-64 and
AArch64 silicon in `factory/test_factory_native.py`.

| Artifact | Target | Producer | API Cost | Instructions | Code Bytes | Proof Size | `odeverify` |
|---|---|---|---:|---:|---:|---:|---:|
| `b3hashr_fast.o` (17 fns, full BLAKE3 + tail calls) | x86-64 | Hand / Ode | — | 3,202 | — | 455 KB | — |
| `b3hashr_arm64_fast.o` (8 fns, full BLAKE3, 100% Ode + 4-way NEON) | AArch64 | Hand / Ode | — | 1,891 | 7,564 | — | — |
| `ode_chacha20_blocks16` (16-block AVX-512, 1,024 B/call, 9.41 GiB/s Zen 5) | x86-64 | Hand / Ode | — | 1,090 | 6,921 | 26 B | 0.042 s |
| `ode_chacha20_blocks4_arm64` (4-block NEON, 256 B/call, 1.70 GiB/s M6) | AArch64 | Hand / Ode | — | 1,759 | 7,036 | 31 B | 0.035 s |
| `v_row_contradicts`, `v_row_sum16`, `v_bytes_eq` (6 fns) | x86-64 & AArch64 | Hand / Ode | — | 110 | 440 | 4.8 KB | < 0.2 s |
| `base64_char_val_x86_64` (1.62x Zen 5 winner) | x86-64 | `claude-sonnet-5.5` (opt) | $0.0055 | 30 | 93 | 577 B | 0.004 s |
| `base64_char_val_arm64` (1.55x Apple M6 winner) | AArch64 | `gpt-5-mini` (opt) | $0.0586 | 31 | 124 | 1,164 B | 0.004 s |
| `base64_encode_char_x86_64` | x86-64 | `deepseek-v3.2` (t1) | $0.0009 | 21 | 70 | 225 B | 0.004 s |
| `base64_encode_char_arm64` | AArch64 | `deepseek-v3.2` (t1) | $0.0009 | 18 | 72 | 225 B | 0.004 s |
| `base64_valid_quad_x86_64` | x86-64 | `claude-sonnet-5.5` (t2) | $0.1116 | 86 | 275 | 11,052 B | 0.017 s |
| `base64_valid_quad_arm64` | AArch64 | `claude-sonnet-5.5` (t2) | $0.0936 | 85 | 340 | 12,998 B | 0.028 s |
| `der_tlv_len_x86_64` (1.28x Zen 5 winner) | x86-64 | `devstral-2512` (opt) | $0.0054 | 43 | 146 | 1,069 B | 0.005 s |
| `der_tlv_len_arm64` (1.33x Apple M6 winner) | AArch64 | `devstral-2512` (opt) | $0.0397 | 45 | 180 | 2,214 B | 0.005 s |
| `der_walk_seq_x86_64` | x86-64 | `claude-sonnet-5.5` (t2) | $0.0875 | 52 | 194 | 1,918 B | 0.005 s |
| `der_walk_seq_arm64` | AArch64 | `claude-sonnet-5.5` (t2) | $0.0860 | 69 | 276 | 3,118 B | 0.006 s |
| `lz4_ext_len_x86_64` | x86-64 | `deepseek-v3.2` (t3) | $0.0029 | 18 | 67 | 781 B | 0.004 s |
| `lz4_ext_len_arm64` | AArch64 | `deepseek-v3.2` (t1) | $0.0009 | 16 | 64 | 815 B | 0.003 s |
| `lz4_pad_lit32_x86_64` | x86-64 | `deepseek-v3.2` (t2) | $0.0018 | 14 | 46 | 565 B | 0.004 s |
| `lz4_pad_lit32_arm64` | AArch64 | `deepseek-v3.2` (t2) | $0.0021 | 15 | 60 | 522 B | 0.003 s |
| `chacha20_qround_4x_x86_64` | x86-64 | `deepseek-v3.2` (t1) | $0.0011 | 29 | 127 | 27 B | 0.005 s |
| `chacha20_qround_4x_arm64` | AArch64 | `deepseek-v3.2` (t1) | $0.0012 | 33 | 132 | 27 B | 0.004 s |
| `sha256_big_sigma_4x_x86_64` | x86-64 | `deepseek-v3.2` (t2) | $0.0029 | 27 | 117 | 28 B | 0.004 s |
| `sha256_big_sigma_4x_arm64` | AArch64 | `deepseek-v3.2` (t2) | $0.0027 | 27 | 108 | 28 B | 0.003 s |
| `utf8_is_ascii_x86_64` | x86-64 | `deepseek-v3.2` (t1) | $0.0009 | 14 | 52 | 477 B | 0.004 s |
| `utf8_is_ascii_arm64` | AArch64 | `deepseek-v3.2` (t1) | $0.0009 | 13 | 52 | 530 B | 0.004 s |
| `adler32_s1_x86_64` | x86-64 | `deepseek-v3.2` (t4) | $0.0046 | 13 | 51 | 1,087 B | 0.004 s |
| `adler32_s1_arm64` | AArch64 | `deepseek-v3.2` (t1) | $0.0017 | 15 | 60 | 1,102 B | 0.004 s |
| `v_row_all_zero_x86_64` | x86-64 | `deepseek-v3.2` (t3) | $0.0026 | 15 | 50 | 506 B | 0.004 s |
| `v_row_all_zero_arm64` | AArch64 | `deepseek-v3.2` (t1) | $0.0010 | 13 | 52 | 563 B | 0.004 s |
| `v_arm64_rd_valid_x86_64` | x86-64 | `deepseek-v3.2` (t1) | $0.0008 | 8 | 30 | 67 B | 0.004 s |
| `v_arm64_rd_valid_arm64` | AArch64 | `deepseek-v3.2` (t1) | $0.0009 | 8 | 32 | 238 B | 0.004 s |
| `chacha20_double_round_4x_x86_64` (Wave 2) | x86-64 | `deepseek-v3.2` (t1) | $0.0016 | 55 | 245 | 33 B | 0.005 s |
| `chacha20_double_round_4x_arm64` (Wave 2) | AArch64 | `deepseek-v3.2` (t3) | $0.0057 | 51 | 204 | 33 B | 0.005 s |
| `varint_decode_u32_x86_64` (Wave 2) | x86-64 | `gpt-5-mini` (t2) | $0.0286 | 81 | 325 | 2,737 B | 0.006 s |
| `varint_decode_u32_arm64` (Wave 2) | AArch64 | `deepseek-v3.2` (t2) | $0.0030 | 99 | 396 | 2,090 B | 0.005 s |
| `utf8_decode_2byte_x86_64` (Wave 2) | x86-64 | `claude-sonnet-5.5` (t2) | $0.0696 | 24 | 92 | 542 B | 0.005 s |
| `utf8_decode_2byte_arm64` (Wave 2) | AArch64 | `claude-sonnet-5.5` (t3) | $0.1078 | 38 | 152 | 471 B | 0.004 s |
| `hex_decode_byte_x86_64` (Wave 2) | x86-64 | `gpt-5-mini` (t1) | $0.0121 | 55 | 173 | 7,051 B | 0.006 s |
| `hex_decode_byte_arm64` (Wave 2) | AArch64 | `gpt-5-mini` (t2) | $0.0172 | 49 | 196 | 3,189 B | 0.004 s |
| `inet_sum16_x86_64` (Wave 2) | x86-64 | `deepseek-v3.2` (t1) | $0.0012 | 19 | 72 | 1,344 B | 0.004 s |
| `inet_sum16_arm64` (Wave 2) | AArch64 | `deepseek-v3.2` (t3) | $0.0033 | 21 | 84 | 1,287 B | 0.004 s |
| `chacha20_block_x86_64` (full 20-round RFC 8439) | x86-64 | Hand / Ode | — | 477 | 2,131 | 23 B | 0.009 s |
| `chacha20_block_arm64` (full 20-round RFC 8439) | AArch64 | Hand / Ode | — | 437 | 1,748 | 23 B | 0.008 s |

**Combined Factory totals (`factory/verified/`: 38 verified artifacts, 19 routines x 2 targets, incl. 4
promoted real-silicon speed winners from `paper/PERF-MODEL-EXPERIMENT.md`):** 2,164 verified machine
instructions (counting helper + entry functions together), 8,688 code bytes, 60,746 proof bytes total,
**0.210 s** sum of all 38 `odeverify` runs, and **$0.7686** total winning-run API spend for the 36
AI-generated artifacts ($0.5185 Wave 1 + $0.2501 Wave 2; 25/36 solved by `deepseek-v3.2`, 3/36 by
`gpt-5-mini`, 8/36 by `claude-sonnet-5.5`).

### Wave 1 Findings Queued for Wave 2
Running Wave 1 surfaced four concrete engineering improvements (two fixed immediately during Wave 1;
two logged for Wave 2):
1. **Fixed in Wave 1:** `core/x86.tab` generalized `pslld128`/`psrld128` to support both 2-operand SSE
   and 3-operand VEX (`vpslld`/`vpsrld`) encodings; `arm64/arm64.tab` gained Row 50 `and_rrr`
   (`and D64, S64, P64`) cross-checked on Apple Silicon (8,600 instances, 0 differences) and proved
   in `arm64/agree/Agree.lean` (50/50 rows); `arm64/asm.py` fixed `written()` to ignore condition flags
   inside `inline fn`; `proof-core/statement.py` added `requires A == B` for linear expressions.
2. **Logged for Wave 2 (`base64_validate` whole-stream & `base64_encode12`):** (a) preserving
   clean-frame marks (`s.q.fq`) across a loop `place` so AArch64 callers that make calls inside loops
   do not have to stash `x30` in a callee-saved register; (b) letting a contract state an upper bound
   on a returned value (such as `r < 256` for `ode_b64_letter`) or letting a callee write a non-word
   slice of its caller's output buffer; (c) speeding up `prove.py`'s `specGoal` when a recursive
   definition calls a multi-branch helper several times per step.

*Ode stands for Obsessively Double-checking Everything.*
