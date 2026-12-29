#!/usr/bin/env python3
"""Four multi-field table tasks for Crucible 36 (`parallel` vs `soa` vs `aos`).

Every task computes a recurrence or histogram into a fixed-size multi-field
local table in Pass 1 and performs random multi-field lookups in Pass 2, so
materializing the table is genuinely required. All three arms share the exact
same exported specification and 52-char BLAKE3-256 Accord contract ID per task.
"""
from __future__ import annotations

import ctypes
import random
import struct

ARM_GUIDES = {
    "parallel": """\
## Local Table Representation (`parallel` arm — explicit parallel arrays)
This arm uses standard Ode 2.0 parallel local arrays (one array per field):
```ode
var starts: [8]vartime u32
var cnts: [8]vartime u32
for i in 0..8
    invariant starts[0..i] == [f_start(x, j) for j in 0..8][0..i],
              cnts[0..i] == [f_cnt(x, j) for j in 0..8][0..i]
{
    starts[i] := ...
    cnts[i] := ...
}
for i in 0..16
    invariant starts == [f_start(x, j) for j in 0..8],
              cnts == [f_cnt(x, j) for j in 0..8],
              dst[0..i] == expected_out(x, qs)[0..i]
{
    let idx = u64(qs[i]) & 7
    dst[i] := starts[idx] +% cnts[idx]
}
```
Notice:
- Use `var arr: [N]vartime T` for each field of the table (`[N]Record` arrays are not used in this arm).
- Carry whole-array invariants (`starts == [...], cnts == [...]`) into the lookup loop so the verifier knows the table contents when indexing by `idx`.
- Use `+%`, `-%`, `^`, `>>>`, `<<`, `&`, `|` for wrapping/bitwise arithmetic; `u32(...)` / `u16(...)` / `u8(...)` / `u64(...)` for explicit casts.""",

    "soa": """\
## Local Table Representation (`soa` arm — `[N]Record` lowered to Structure-of-Arrays)
This arm supports fixed-size local arrays of `record` values, lowered to Structure-of-Arrays (one contiguous array per field):
```ode
record Rank {
    start: vartime u32,
    cnt: vartime u32,
}
...
var tab: [8]Rank
for i in 0..8
    invariant tab[0..i] == [Rank { start: f_start(x, j), cnt: f_cnt(x, j) } for j in 0..8][0..i]
{
    tab[i].start := ...
    tab[i].cnt := ...
}
for i in 0..16
    invariant tab == [Rank { start: f_start(x, j), cnt: f_cnt(x, j) } for j in 0..8],
              dst[0..i] == expected_out(x, qs)[0..i]
{
    let idx = u64(qs[i]) & 7
    dst[i] := tab[idx].start +% tab[idx].cnt
}
```
Notice:
- Declare a `record` with primitive integer fields (`vartime u8`, `vartime u16`, `vartime u32`, `vartime u64`) and `var tab: [N]Rec`.
- Read and write elements with `tab[i].field` and `tab[i].field := expr`.
- In loop invariants, write either `tab[0..i] == [Rec { f1: ..., f2: ... } for j in 0..N][0..i]` / `tab == [Rec { ... } for j in 0..N]`, or per-field `tab.f1[0..i] == ...`.
- Keep the exported `extern "C" fn` signature and `spec fn` definitions verbatim so the contract ID matches.""",

    "aos": """\
## Local Table Representation (`aos` arm — `[N]Record` lowered to contiguous Array-of-Structures)
This arm supports fixed-size local arrays of `record` values, lowered to contiguous Array-of-Structures (interleaved entries in one contiguous buffer):
```ode
record Rank {
    start: vartime u32,
    cnt: vartime u32,
}
...
var tab: [8]Rank
for i in 0..8
    invariant tab[0..i] == [Rank { start: f_start(x, j), cnt: f_cnt(x, j) } for j in 0..8][0..i]
{
    tab[i].start := ...
    tab[i].cnt := ...
}
for i in 0..16
    invariant tab == [Rank { start: f_start(x, j), cnt: f_cnt(x, j) } for j in 0..8],
              dst[0..i] == expected_out(x, qs)[0..i]
{
    let idx = u64(qs[i]) & 7
    dst[i] := tab[idx].start +% tab[idx].cnt
}
```
Notice:
- Declare a `record` with primitive integer fields (`vartime u8`, `vartime u16`, `vartime u32`, `vartime u64`) and `var tab: [N]Rec`.
- Read and write elements with `tab[i].field` and `tab[i].field := expr`.
- In loop invariants, write record comprehensions: `tab[0..i] == [Rec { f1: ..., f2: ... } for j in 0..N][0..i]` and `tab == [Rec { ... } for j in 0..N]`.
- Keep the exported `extern "C" fn` signature and `spec fn` definitions verbatim so the contract ID matches.""",
}


# ---------------------------------------------------------------------------
# Task 1: zstd_ranks — 8-entry 2x u32 (8 B/entry) histogram + prefix-sum rank table
# ---------------------------------------------------------------------------
_ZSTD_RANKS_SPEC = """\
spec fn zeros8() -> [8]u8 { [0 for j in 0..8] }
spec fn hist_step(h: [8]u8, b: u8) -> [8]u8 {
    let idx = u64(b) & 7
    h with [idx: u8((u64(h[idx]) + 1) & 255)]
}
spec fn hist_n(lens: [16]u8, n: nat) -> [8]u8 decreases n {
    if n == 0 { zeros8() } else { hist_step(hist_n(lens, n - 1), lens[n - 1]) }
}
spec fn prefix_sum(h: [8]u8, k: nat) -> u32 decreases k {
    if k == 0 { 0 } else { prefix_sum(h, k - 1) +% u32(h[k - 1]) }
}
spec fn rank_cnt(lens: [16]u8, b: nat) -> u32 { u32(hist_n(lens, 16)[b]) }
spec fn rank_start(lens: [16]u8, b: nat) -> u32 { prefix_sum(hist_n(lens, 16), b) }
spec fn zstd_ranks_out(lens: [16]u8) -> [16]u32 {
    [rank_start(lens, u64(lens[j]) & 7) +% rank_cnt(lens, u64(lens[j]) & 7) for j in 0..16]
}"""

_ZSTD_RANKS_SIG = """\
extern "C" fn zstd_ranks(out dst: [16]u32, lens: [16]vartime u8)
    ensures dst == zstd_ranks_out(lens)
    stack(256)"""

_ZSTD_RANKS_PAR = _ZSTD_RANKS_SPEC + "\n\n" + _ZSTD_RANKS_SIG + """
{
    var h: [8]vartime u8
    for i in 0..8 invariant h[0..i] == zeros8()[0..i] { h[i] := 0 }
    for i in 0..16 invariant h == hist_n(lens, i) {
        let idx = u64(lens[i]) & 7
        h[idx] := u8((u64(h[idx]) + 1) & 255)
    }
    var cnts: [8]vartime u32
    var starts: [8]vartime u32
    var acc: vartime u32 := 0
    for i in 0..8
        invariant h == hist_n(lens, 16),
                  acc == prefix_sum(hist_n(lens, 16), i),
                  cnts[0..i] == [rank_cnt(lens, j) for j in 0..8][0..i],
                  starts[0..i] == [rank_start(lens, j) for j in 0..8][0..i]
    {
        let c = u32(h[i])
        cnts[i] := c
        starts[i] := acc
        acc := acc +% c
    }
    for i in 0..16
        invariant cnts == [rank_cnt(lens, j) for j in 0..8],
                  starts == [rank_start(lens, j) for j in 0..8],
                  dst[0..i] == zstd_ranks_out(lens)[0..i]
    {
        let b = u64(lens[i]) & 7
        dst[i] := starts[b] +% cnts[b]
    }
}
"""

_ZSTD_RANKS_REC = """\
record Rank {
    cnt: vartime u32,
    start: vartime u32,
}

""" + _ZSTD_RANKS_SPEC + "\n\n" + _ZSTD_RANKS_SIG + """
{
    var h: [8]vartime u8
    for i in 0..8 invariant h[0..i] == zeros8()[0..i] { h[i] := 0 }
    for i in 0..16 invariant h == hist_n(lens, i) {
        let idx = u64(lens[i]) & 7
        h[idx] := u8((u64(h[idx]) + 1) & 255)
    }
    var tab: [8]Rank
    var acc: vartime u32 := 0
    for i in 0..8
        invariant h == hist_n(lens, 16),
                  acc == prefix_sum(hist_n(lens, 16), i),
                  tab[0..i] == [Rank { cnt: rank_cnt(lens, j), start: rank_start(lens, j) } for j in 0..8][0..i]
    {
        let c = u32(h[i])
        tab[i].cnt := c
        tab[i].start := acc
        acc := acc +% c
    }
    for i in 0..16
        invariant tab == [Rank { cnt: rank_cnt(lens, j), start: rank_start(lens, j) } for j in 0..8],
                  dst[0..i] == zstd_ranks_out(lens)[0..i]
    {
        let b = u64(lens[i]) & 7
        dst[i] := tab[b].start +% tab[b].cnt
    }
}
"""


# ---------------------------------------------------------------------------
# Task 2: prefix_pairs — 16-entry 2x u32 (8 B/entry) dual running prefix recurrence
# ---------------------------------------------------------------------------
_PREFIX_PAIRS_SPEC = """\
spec fn psum(a: [16]u32, k: nat) -> u32 decreases k {
    if k == 0 { 0 } else { psum(a, k - 1) +% a[k - 1] }
}
spec fn pxor(a: [16]u32, k: nat) -> u32 decreases k {
    if k == 0 { 0 } else { pxor(a, k - 1) ^ a[k - 1] }
}
spec fn prefix_pairs_out(a: [16]u32, qs: [16]u8) -> [16]u32 {
    [psum(a, (u64(qs[j]) & 15) + 1) ^ pxor(a, (u64(qs[j]) & 15) + 1) for j in 0..16]
}"""

_PREFIX_PAIRS_SIG = """\
extern "C" fn prefix_pairs(out dst: [16]u32, a: [16]vartime u32, qs: [16]vartime u8)
    ensures dst == prefix_pairs_out(a, qs)
    stack(256)"""

_PREFIX_PAIRS_PAR = _PREFIX_PAIRS_SPEC + "\n\n" + _PREFIX_PAIRS_SIG + """
{
    var ps: [16]vartime u32
    var px: [16]vartime u32
    var s: vartime u32 := 0
    var x: vartime u32 := 0
    for i in 0..16
        invariant s == psum(a, i),
                  x == pxor(a, i),
                  ps[0..i] == [psum(a, j + 1) for j in 0..16][0..i],
                  px[0..i] == [pxor(a, j + 1) for j in 0..16][0..i]
    {
        let v = a[i]
        s := s +% v
        x := x ^ v
        ps[i] := s
        px[i] := x
    }
    for i in 0..16
        invariant ps == [psum(a, j + 1) for j in 0..16],
                  px == [pxor(a, j + 1) for j in 0..16],
                  dst[0..i] == prefix_pairs_out(a, qs)[0..i]
    {
        let idx = u64(qs[i]) & 15
        dst[i] := ps[idx] ^ px[idx]
    }
}
"""

_PREFIX_PAIRS_REC = """\
record Prefix2 {
    s: vartime u32,
    x: vartime u32,
}

""" + _PREFIX_PAIRS_SPEC + "\n\n" + _PREFIX_PAIRS_SIG + """
{
    var tab: [16]Prefix2
    var s: vartime u32 := 0
    var x: vartime u32 := 0
    for i in 0..16
        invariant s == psum(a, i),
                  x == pxor(a, i),
                  tab[0..i] == [Prefix2 { s: psum(a, j + 1), x: pxor(a, j + 1) } for j in 0..16][0..i]
    {
        let v = a[i]
        s := s +% v
        x := x ^ v
        tab[i].s := s
        tab[i].x := x
    }
    for i in 0..16
        invariant tab == [Prefix2 { s: psum(a, j + 1), x: pxor(a, j + 1) } for j in 0..16],
                  dst[0..i] == prefix_pairs_out(a, qs)[0..i]
    {
        let idx = u64(qs[i]) & 15
        dst[i] := tab[idx].s ^ tab[idx].x
    }
}
"""


# ---------------------------------------------------------------------------
# Task 3: fse_table — 8-entry mixed-width {cnt: u8, tag: u8, start: u16} (4 B/entry)
# ---------------------------------------------------------------------------
_FSE_TABLE_SPEC = """\
spec fn zeros8() -> [8]u8 { [0 for j in 0..8] }
spec fn hist_step(h: [8]u8, b: u8) -> [8]u8 {
    let idx = u64(b) & 7
    h with [idx: u8((u64(h[idx]) + 1) & 255)]
}
spec fn hist_n(src: [16]u8, n: nat) -> [8]u8 decreases n {
    if n == 0 { zeros8() } else { hist_step(hist_n(src, n - 1), src[n - 1]) }
}
spec fn fse_cnt(src: [16]u8, b: nat) -> u8 { hist_n(src, 16)[b] }
spec fn fse_tag(src: [16]u8, b: nat) -> u8 { u8((u64(hist_n(src, 16)[b]) ^ b) & 255) }
spec fn fse_start(src: [16]u8, b: nat) -> u16 { u16((u64(hist_n(src, 16)[b]) * 32 + b * 17 + 100) & 65535) }
spec fn fse_table_out(src: [16]u8, qs: [16]u8) -> [16]u32 {
    [u32(u64(fse_cnt(src, u64(qs[j]) & 7)) + u64(fse_tag(src, u64(qs[j]) & 7)) + u64(fse_start(src, u64(qs[j]) & 7))) for j in 0..16]
}"""

_FSE_TABLE_SIG = """\
extern "C" fn fse_table(out dst: [16]u32, src: [16]vartime u8, qs: [16]vartime u8)
    ensures dst == fse_table_out(src, qs)
    stack(256)"""

_FSE_TABLE_PAR = _FSE_TABLE_SPEC + "\n\n" + _FSE_TABLE_SIG + """
{
    var h: [8]vartime u8
    for i in 0..8 invariant h[0..i] == zeros8()[0..i] { h[i] := 0 }
    for i in 0..16 invariant h == hist_n(src, i) {
        let idx = u64(src[i]) & 7
        h[idx] := u8((u64(h[idx]) + 1) & 255)
    }
    var cnts: [8]vartime u8
    var tags: [8]vartime u8
    var starts: [8]vartime u16
    for i in 0..8
        invariant h == hist_n(src, 16),
                  cnts[0..i] == [fse_cnt(src, j) for j in 0..8][0..i],
                  tags[0..i] == [fse_tag(src, j) for j in 0..8][0..i],
                  starts[0..i] == [fse_start(src, j) for j in 0..8][0..i]
    {
        let c = h[i]
        cnts[i] := c
        tags[i] := u8((u64(c) ^ i) & 255)
        starts[i] := u16(((u64(c) << 5) + i * 17 + 100) & 65535)
    }
    for i in 0..16
        invariant cnts == [fse_cnt(src, j) for j in 0..8],
                  tags == [fse_tag(src, j) for j in 0..8],
                  starts == [fse_start(src, j) for j in 0..8],
                  dst[0..i] == fse_table_out(src, qs)[0..i]
    {
        let b = u64(qs[i]) & 7
        dst[i] := u32(u64(cnts[b]) + u64(tags[b]) + u64(starts[b]))
    }
}
"""

_FSE_TABLE_REC = """\
record FseSlot {
    cnt: vartime u8,
    tag: vartime u8,
    start: vartime u16,
}

""" + _FSE_TABLE_SPEC + "\n\n" + _FSE_TABLE_SIG + """
{
    var h: [8]vartime u8
    for i in 0..8 invariant h[0..i] == zeros8()[0..i] { h[i] := 0 }
    for i in 0..16 invariant h == hist_n(src, i) {
        let idx = u64(src[i]) & 7
        h[idx] := u8((u64(h[idx]) + 1) & 255)
    }
    var tab: [8]FseSlot
    for i in 0..8
        invariant h == hist_n(src, 16),
                  tab[0..i] == [FseSlot { cnt: fse_cnt(src, j), tag: fse_tag(src, j), start: fse_start(src, j) } for j in 0..8][0..i]
    {
        let c = h[i]
        tab[i].cnt := c
        tab[i].tag := u8((u64(c) ^ i) & 255)
        tab[i].start := u16(((u64(c) << 5) + i * 17 + 100) & 65535)
    }
    for i in 0..16
        invariant tab == [FseSlot { cnt: fse_cnt(src, j), tag: fse_tag(src, j), start: fse_start(src, j) } for j in 0..8],
                  dst[0..i] == fse_table_out(src, qs)[0..i]
    {
        let b = u64(qs[i]) & 7
        dst[i] := u32(u64(tab[b].cnt) + u64(tab[b].tag) + u64(tab[b].start))
    }
}
"""


# ---------------------------------------------------------------------------
# Task 4: tri_prefix — 16-entry 3x u32 (12 B non-power-of-2 stride) triple recurrence
# ---------------------------------------------------------------------------
_TRI_PREFIX_SPEC = """\
spec fn tsum(a: [16]u32, k: nat) -> u32 decreases k {
    if k == 0 { 0 } else { tsum(a, k - 1) +% a[k - 1] }
}
spec fn txor(a: [16]u32, k: nat) -> u32 decreases k {
    if k == 0 { 0 } else { txor(a, k - 1) ^ a[k - 1] }
}
spec fn trot(a: [16]u32, k: nat) -> u32 decreases k {
    if k == 0 { 0 } else { (trot(a, k - 1) >>> 5) +% a[k - 1] }
}
spec fn tri_prefix_out(a: [16]u32, qs: [16]u8) -> [16]u32 {
    [tsum(a, (u64(qs[j]) & 15) + 1) ^ txor(a, (u64(qs[j]) & 15) + 1) ^ trot(a, (u64(qs[j]) & 15) + 1) for j in 0..16]
}"""

_TRI_PREFIX_SIG = """\
extern "C" fn tri_prefix(out dst: [16]u32, a: [16]vartime u32, qs: [16]vartime u8)
    ensures dst == tri_prefix_out(a, qs)
    stack(384)"""

_TRI_PREFIX_PAR = _TRI_PREFIX_SPEC + "\n\n" + _TRI_PREFIX_SIG + """
{
    var ps: [16]vartime u32
    var px: [16]vartime u32
    var pr: [16]vartime u32
    var s: vartime u32 := 0
    var x: vartime u32 := 0
    var r: vartime u32 := 0
    for i in 0..16
        invariant s == tsum(a, i),
                  x == txor(a, i),
                  r == trot(a, i),
                  ps[0..i] == [tsum(a, j + 1) for j in 0..16][0..i],
                  px[0..i] == [txor(a, j + 1) for j in 0..16][0..i],
                  pr[0..i] == [trot(a, j + 1) for j in 0..16][0..i]
    {
        let v = a[i]
        s := s +% v
        x := x ^ v
        r := (r >>> 5) +% v
        ps[i] := s
        px[i] := x
        pr[i] := r
    }
    for i in 0..16
        invariant ps == [tsum(a, j + 1) for j in 0..16],
                  px == [txor(a, j + 1) for j in 0..16],
                  pr == [trot(a, j + 1) for j in 0..16],
                  dst[0..i] == tri_prefix_out(a, qs)[0..i]
    {
        let idx = u64(qs[i]) & 15
        dst[i] := ps[idx] ^ px[idx] ^ pr[idx]
    }
}
"""

_TRI_PREFIX_REC = """\
record Prefix3 {
    s: vartime u32,
    x: vartime u32,
    r: vartime u32,
}

""" + _TRI_PREFIX_SPEC + "\n\n" + _TRI_PREFIX_SIG + """
{
    var tab: [16]Prefix3
    var s: vartime u32 := 0
    var x: vartime u32 := 0
    var r: vartime u32 := 0
    for i in 0..16
        invariant s == tsum(a, i),
                  x == txor(a, i),
                  r == trot(a, i),
                  tab[0..i] == [Prefix3 { s: tsum(a, j + 1), x: txor(a, j + 1), r: trot(a, j + 1) } for j in 0..16][0..i]
    {
        let v = a[i]
        s := s +% v
        x := x ^ v
        r := (r >>> 5) +% v
        tab[i].s := s
        tab[i].x := x
        tab[i].r := r
    }
    for i in 0..16
        invariant tab == [Prefix3 { s: tsum(a, j + 1), x: txor(a, j + 1), r: trot(a, j + 1) } for j in 0..16],
                  dst[0..i] == tri_prefix_out(a, qs)[0..i]
    {
        let idx = u64(qs[i]) & 15
        dst[i] := tab[idx].s ^ tab[idx].x ^ tab[idx].r
    }
}
"""


def _rotr32(v: int, n: int) -> int:
    return ((v >> n) | ((v << (32 - n)) & 0xFFFFFFFF)) & 0xFFFFFFFF


def check_native(task_id: str, lib: ctypes.CDLL, sym: str) -> None:
    """Run randomized native C-ABI vectors against Python reference semantics."""
    fn = getattr(lib, sym)
    fn.restype = None
    rng = random.Random(20261229 + sum(ord(c) for c in task_id))
    if task_id == "zstd_ranks":
        fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        for _ in range(32):
            lens = [rng.randrange(256) for _ in range(16)]
            h = [0] * 8
            for b in lens:
                h[b & 7] = (h[b & 7] + 1) & 255
            starts = []
            acc = 0
            for c in h:
                starts.append(acc)
                acc = (acc + c) & 0xFFFFFFFF
            exp = [(starts[b & 7] + h[b & 7]) & 0xFFFFFFFF for b in lens]
            out = (ctypes.c_uint32 * 16)()
            fn(out, (ctypes.c_uint8 * 16)(*lens))
            assert list(out) == exp, (list(out), exp)
    elif task_id == "prefix_pairs":
        fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
        for _ in range(32):
            a = [rng.randrange(1 << 32) for _ in range(16)]
            qs = [rng.randrange(256) for _ in range(16)]
            ps, px = [], []
            s = x = 0
            for v in a:
                s = (s + v) & 0xFFFFFFFF
                x = (x ^ v) & 0xFFFFFFFF
                ps.append(s)
                px.append(x)
            exp = [(ps[q & 15] ^ px[q & 15]) & 0xFFFFFFFF for q in qs]
            out = (ctypes.c_uint32 * 16)()
            fn(out, (ctypes.c_uint32 * 16)(*a), (ctypes.c_uint8 * 16)(*qs))
            assert list(out) == exp, (list(out), exp)
    elif task_id == "fse_table":
        fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
        for _ in range(32):
            src = [rng.randrange(256) for _ in range(16)]
            qs = [rng.randrange(256) for _ in range(16)]
            h = [0] * 8
            for b in src:
                h[b & 7] = (h[b & 7] + 1) & 255
            starts = [((c * 32 + b * 17 + 100) & 0xFFFF) for b, c in enumerate(h)]
            exp = [(h[q & 7] + ((h[q & 7] ^ (q & 7)) & 255) + starts[q & 7]) & 0xFFFFFFFF for q in qs]
            out = (ctypes.c_uint32 * 16)()
            fn(out, (ctypes.c_uint8 * 16)(*src), (ctypes.c_uint8 * 16)(*qs))
            assert list(out) == exp, (list(out), exp)
    elif task_id == "tri_prefix":
        fn.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
        for _ in range(32):
            a = [rng.randrange(1 << 32) for _ in range(16)]
            qs = [rng.randrange(256) for _ in range(16)]
            ps, px, pr = [], [], []
            s = x = r = 0
            for v in a:
                s = (s + v) & 0xFFFFFFFF
                x = (x ^ v) & 0xFFFFFFFF
                r = (_rotr32(r, 5) + v) & 0xFFFFFFFF
                ps.append(s)
                px.append(x)
                pr.append(r)
            exp = [(ps[q & 15] ^ px[q & 15] ^ pr[q & 15]) & 0xFFFFFFFF for q in qs]
            out = (ctypes.c_uint32 * 16)()
            fn(out, (ctypes.c_uint32 * 16)(*a), (ctypes.c_uint8 * 16)(*qs))
            assert list(out) == exp, (list(out), exp)
    else:
        raise ValueError(f"unknown task: {task_id}")


TASKS = {
    "zstd_ranks": {
        "fn": "zstd_ranks",
        "kind": "2x u32 (8 B stride), histogram + prefix sum",
        "spec": _ZSTD_RANKS_SPEC,
        "sig": _ZSTD_RANKS_SIG,
        "refs": {"parallel": _ZSTD_RANKS_PAR, "soa": _ZSTD_RANKS_REC, "aos": _ZSTD_RANKS_REC},
    },
    "prefix_pairs": {
        "fn": "prefix_pairs",
        "kind": "2x u32 (8 B stride), dual running recurrence",
        "spec": _PREFIX_PAIRS_SPEC,
        "sig": _PREFIX_PAIRS_SIG,
        "refs": {"parallel": _PREFIX_PAIRS_PAR, "soa": _PREFIX_PAIRS_REC, "aos": _PREFIX_PAIRS_REC},
    },
    "fse_table": {
        "fn": "fse_table",
        "kind": "{u8, u8, u16} (4 B mixed-width stride), histogram + prefix",
        "spec": _FSE_TABLE_SPEC,
        "sig": _FSE_TABLE_SIG,
        "refs": {"parallel": _FSE_TABLE_PAR, "soa": _FSE_TABLE_REC, "aos": _FSE_TABLE_REC},
    },
    "tri_prefix": {
        "fn": "tri_prefix",
        "kind": "3x u32 (12 B non-power-of-2 stride), triple recurrence",
        "spec": _TRI_PREFIX_SPEC,
        "sig": _TRI_PREFIX_SIG,
        "refs": {"parallel": _TRI_PREFIX_PAR, "soa": _TRI_PREFIX_REC, "aos": _TRI_PREFIX_REC},
    },
}
