"""The task `verifier_arm64_decode`: 64 AArch64 instruction words to 128 records for the Stage-8 verifier.

Each word gives two records of 16 bytes (`op, dst, src, imm`): a `MOV_RR` that moves the first source of a
three-operand `add`/`sub` into its destination (or `MOV_RR 0, 0`, which changes nothing), then the operation.
So instruction `i` is at record `2 * i` and a branch to instruction `t` goes to record `2 * t`, with no second
pass over the code. What is not one of eleven forms, names a register other than x0..x3 and x8..x11, would
overwrite its own second source, or branches outside the block gives two records of zeros, and the result is 0.

What is tested:

- the task's files agree: the reference has the contract the task names, the header the coder is given is
  the reference's, and the harness calls the function by that contract's identifier;
- the reference is `shown` by the verifier in Lean (`odeverify`) and the one in Rust (`ode-verify2`), for
  x86-64 and AArch64, with one contract identifier;
- the specification file says what a model written here from the bits says (the model shares nothing with
  it): on the code Ode itself writes for four small functions, on every form with every register, on
  branches to both ends of the block and one step outside, on every single bit of every form turned over,
  and on words made at random;
- on this machine (Linux x86-64, or macOS on AArch64) the packed code is run: what it writes and returns is
  what the model says, and it writes nothing beside its 2048 bytes; the task's harness passes on it as the
  suite runs it;
- the harness is no rubber stamp: fourteen decoders in C, each wrong in one way, each fail it, and the one
  that is right passes (Linux x86-64);
- by hand: the records of the four functions, written out here.
"""
import json
import os
import platform
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for _d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck"), os.path.join(ROOT, "paper", "EXPERIMENTS")):
    if _d not in sys.path:
        sys.path.insert(0, _d)

import ode
import ode_audit
import ode_canon
import ode_tool
import ode_unified
import run_suite

TASKS = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks")
STORES = (os.path.join(ROOT, "std"), TASKS, os.path.join(ROOT, "proof-core", "examples", "ebpf"))
with open(os.path.join(TASKS, "verifier_arm64_decode.json"), encoding="utf-8") as _f:
    TASK = json.load(_f)
REFERENCE = os.path.join(ROOT, TASK["reference_solution"])
HARNESS = os.path.join(ROOT, TASK["native_harness"])
ENTRY = TASK["entry_fn"]
IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
IS_MAC_ARM64 = platform.system() == "Darwin" and platform.machine() in ("arm64", "aarch64")
HOST = "x86_64" if IS_LINUX_X86 else "arm64" if IS_MAC_ARM64 else None
CC = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")

RET = 0xD65F03C0
REG = {0: 0, 1: 1, 2: 2, 3: 3, 8: 4, 9: 5, 10: 6, 11: 7}              # x0..x3, x8..x11
COND = {3: 0, 2: 1, 9: 2, 8: 3, 0: 4}                                  # lo, hs, ls, hi, eq
NOTHING = (2, 0, 0, 0)                                                 # MOV_RR 0, 0

# The four functions of the Stage-8 test (`proof-core/test_verifier_ode.py`), and their records by hand.
REAL = {
    "add3_plus7": ("""\
fn add3_plus7(a: number, b: number, c: number) -> u64
    requires a <= 1000000000, b <= 1000000000, c <= 1000000000
    returns a + b + c + 7
    trace depends on a, b, c
    stack 0
{
    let s1: u64 := a + b
    let s2: u64 := s1 + c
    return s2 + 7
}
""", [  # add x8, x0, x1; add x8, x8, x2; add x0, x8, 7; ret
        (2, 4, 0, 0), (3, 4, 1, 0), (2, 4, 4, 0), (3, 4, 2, 0), (2, 0, 4, 0), (4, 0, 0, 7), NOTHING, (12, 0, 0, 0)]),
    "guarded_sub_dead": ("""\
fn guarded_sub_dead(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000, b <= a
    returns a - b
    trace depends on a, b
    stack 0
{
    if a < b { return 999 }
    return a - b
}
""", [  # cmp x0, x1; b.hs 4; mov x0, 999; ret; sub x0, x0, x1; ret
        NOTHING, (8, 0, 1, 0), NOTHING, (10, 1, 0, 8), NOTHING, (1, 0, 0, 999), NOTHING, (12, 0, 0, 0),
        (2, 0, 0, 0), (5, 0, 1, 0), NOTHING, (12, 0, 0, 0)]),
    "branch_both_live": ("""\
fn branch_both_live(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000
    returns a + b
    trace depends on a, b
    stack 0
{
    if a < b {
        let d: u64 := b - a
        let t: u64 := a + a
        return t + d
    }
    let d2: u64 := a - b
    let t2: u64 := b + b
    return t2 + d2
}
""", [  # cmp x0, x1; b.hs 6; sub x8, x1, x0; add x9, x0, x0; add x0, x9, x8; ret; sub x8, x0, x1; add x9, x1, x1; add x0, x9, x8; ret
        NOTHING, (8, 0, 1, 0), NOTHING, (10, 1, 0, 12), (2, 4, 1, 0), (5, 4, 0, 0), (2, 5, 0, 0), (3, 5, 0, 0),
        (2, 0, 5, 0), (3, 0, 4, 0), NOTHING, (12, 0, 0, 0), (2, 4, 0, 0), (5, 4, 1, 0), (2, 5, 1, 0), (3, 5, 1, 0),
        (2, 0, 5, 0), (3, 0, 4, 0), NOTHING, (12, 0, 0, 0)]),
    "eq_branch_post": ("""\
fn eq_branch_post(a: number, b: number) -> u64
    requires a <= 1000, b <= 1000
    returns a + b
    trace depends on a, b
    stack 0
{
    if a != b {
        return a + b
    }
    return a + a
}
""", [  # cmp x0, x1; b.eq 4; add x0, x0, x1; ret; add x0, x0, x0; ret
        NOTHING, (8, 0, 1, 0), NOTHING, (10, 4, 0, 8), (2, 0, 0, 0), (3, 0, 1, 0), NOTHING, (12, 0, 0, 0),
        (2, 0, 0, 0), (3, 0, 0, 0), NOTHING, (12, 0, 0, 0)]),
}


def signed(v, bits):
    return v - (1 << bits) if v >> (bits - 1) else v


def model_word(w, i):
    """The two records of the word `w` at instruction `i`, or None where the word is not taken. By the bits
    of the instruction as the AArch64 manual has them; this shares nothing with the specification file."""
    d, n, m = w & 31, (w >> 5) & 31, (w >> 16) & 31
    if w == RET:
        return NOTHING, (12, 0, 0, 0)
    if w >> 26 == 0b000101:                                             # b
        t = i + signed(w & 0x3FFFFFF, 26)
        return (NOTHING, (11, 0, 0, 2 * t)) if 0 <= t <= 63 else None
    if w >> 24 == 0b01010100 and not w & 16:                            # b.cond
        t, c = i + signed((w >> 5) & 0x7FFFF, 19), w & 15
        return (NOTHING, (10, COND[c], 0, 2 * t)) if 0 <= t <= 63 and c in COND else None
    if w & 0xFFE00000 == 0xD2800000:                                    # movz xd, #imm16
        return (NOTHING, (1, REG[d], 0, (w >> 5) & 0xFFFF)) if d in REG else None
    if w & 0xFFE0FFE0 == 0xAA0003E0:                                    # mov xd, xm
        return (NOTHING, (2, REG[d], REG[m], 0)) if d in REG and m in REG else None
    if w & 0xBFE0FC00 == 0x8B000000:                                    # add / sub xd, xn, xm
        if d in REG and n in REG and m in REG and (d != m or d == n):
            return (2, REG[d], REG[n], 0), (5 if w & 0x40000000 else 3, REG[d], REG[m], 0)
        return None
    if w & 0xBFC00000 == 0x91000000:                                    # add / sub xd, xn, #imm12
        if d in REG and n in REG:
            return (2, REG[d], REG[n], 0), (6 if w & 0x40000000 else 4, REG[d], 0, (w >> 10) & 0xFFF)
        return None
    if w & 0xFFE0FC1F == 0xEB00001F:                                    # cmp xn, xm
        return (NOTHING, (8, REG[n], REG[m], 0)) if n in REG and m in REG else None
    if w & 0xFFC0001F == 0xF100001F:                                    # cmp xn, #imm12
        return (NOTHING, (9, REG[n], 0, (w >> 10) & 0xFFF)) if n in REG else None
    return None


def model(words):
    """(the 2048 bytes, the result) for 64 words."""
    assert len(words) == 64
    out, all_ok = bytearray(2048), 1
    for i, w in enumerate(words):
        two = model_word(w, i)
        if two is None:
            all_ok = 0
            continue
        struct.pack_into("<8I", out, 32 * i, *two[0], *two[1])
    return bytes(out), all_ok


def records(out):
    return [struct.unpack_from("<4I", out, 16 * k) for k in range(len(out) // 16)]


def block(words):
    """64 words: the words given, then `ret`."""
    assert len(words) <= 64
    return list(words) + [RET] * (64 - len(words))


def plain(recs, n):
    """The records of the first `n` instructions as a decoder gives them that writes a `MOV_RR` only where one
    is needed (the Stage-8 test's, in Python): a move of a register to itself left out, and a branch to the
    place its target instruction then has."""
    keep, place = [], {}
    for i in range(n):
        place[2 * i] = len(keep)
        a, b = recs[2 * i], recs[2 * i + 1]
        if not (a[0] == 2 and a[1] == a[2]):
            keep.append(a)
        keep.append(b)
    return [(op, dst, src, place[imm] if op in (10, 11) else imm) for op, dst, src, imm in keep]


def mk(form, d=1, n=2, m=9, imm=5, i=0, t=1):
    """A word of the form with that Stage-8 opcode."""
    return {
        1: 0xD2800000 | (imm & 0xFFFF) << 5 | d,
        2: 0xAA0003E0 | m << 16 | d,
        3: 0x8B000000 | m << 16 | n << 5 | d,
        4: 0x91000000 | (imm & 0xFFF) << 10 | n << 5 | d,
        5: 0xCB000000 | m << 16 | n << 5 | d,
        6: 0xD1000000 | (imm & 0xFFF) << 10 | n << 5 | d,
        8: 0xEB00001F | m << 16 | n << 5,
        9: 0xF100001F | (imm & 0xFFF) << 10 | n << 5,
        10: 0x54000000 | ((t - i) & 0x7FFFF) << 5 | (imm & 15),
        11: 0x14000000 | (t - i) & 0x3FFFFFF,
        12: RET,
    }[form]


FORMS = (1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12)


def sample_blocks(seed=20261130, random_blocks=24):
    """[(what, 64 words)]: the cases of the docstring."""
    out, pending = [], []

    def push(what, w):
        pending.append(w)
        if len(pending) == 64:
            flush(what)

    def flush(what):
        if pending:
            out.append((what, block(pending)))
            del pending[:]

    out.append(("sixty-four ret", block([])))
    out.append(("sixty-four zeros", [0] * 64))
    for form in FORMS[:8]:
        for r in range(32):
            push("registers", mk(form, d=r))
            push("registers", mk(form, n=r))
            push("registers", mk(form, m=r))
    flush("registers")
    some = (0, 1, 2, 3, 8, 9, 10, 11, 4, 31)
    for form in (3, 5):
        for d in some:
            for n in some:
                for m in some:
                    push("three registers", mk(form, d=d, n=n, m=m))
    flush("three registers")
    for imm in (0, 1, 255, 256, 999, 4095, 4096, 32768, 65535):
        for form in (1, 4, 6, 9):
            push("numbers", mk(form, imm=imm))
    flush("numbers")
    for form in (10, 11):
        bits = 19 if form == 10 else 26
        for i in (0, 1, 31, 62, 63):
            for t in (0, 63, i, -1, 64, i + (1 << (bits - 1)) - 1, i - (1 << (bits - 1))):
                words = block([])
                words[i] = mk(form, imm=3, i=i, t=t)
                out.append(("branches", words))
    for c in range(16):
        push("conditions", mk(10, imm=c))
        push("conditions", mk(10, imm=c) | 16)
    flush("conditions")
    for form in FORMS:
        w = mk(form, imm=3 if form == 10 else 5)
        push("bits", w)
        for bit in range(32):
            push("bits", w ^ (1 << bit))
    flush("bits")
    rng = random.Random(seed)
    for _ in range(random_blocks):
        words = []
        for i in range(64):
            kind, form = rng.randrange(4), rng.choice(FORMS)
            if kind == 0:
                words.append(rng.getrandbits(32))
            elif kind == 1:
                words.append(mk(form, d=0, n=0, m=0, imm=0, i=0, t=0) ^ rng.getrandbits(21))
            else:
                reg = lambda: rng.choice(some[:8])
                words.append(mk(form, d=reg(), n=reg(), m=reg(), imm=rng.choice((0, 3, 8, 11)) if form == 10 else rng.getrandbits(16),
                                i=i, t=rng.randrange(64)))
        out.append(("random", words))
    return out


def real_words(name, td):
    """The AArch64 words Ode writes for one of the four functions."""
    src = os.path.join(td, f"real_{name}.ode")
    with open(src, "w", encoding="utf-8") as f:
        f.write(REAL[name][0])
    parsed = ode_unified.parse_unified(REAL[name][0], src, c_abi_fn=name, stores=STORES[:1])
    _, compiled = ode_tool.compile_source(src, target="arm64", parsed=parsed)
    elf = ode_audit.parse_elf64(next(c for c in compiled if c["symbol"] == name)["elf"])
    text = bytes(elf["by_name"][".text"][0]["body"])
    return list(struct.unpack(f"<{len(text) // 4}I", text))


def pack(arch, td):
    """The reference, packed for `arch` with both verifiers: (the object file, what `pack_verified` gives)."""
    obj = os.path.join(td, f"decode_{arch}.o")
    res = ode_audit.pack_verified(REFERENCE, None, obj, os.path.join(td, f"decode_{arch}.proof"), fn_name=ENTRY, target=arch,
                                  c_abi=True, verifier="both", stores=STORES)
    return obj, res


def text_and_entry(obj, symbol):
    """An AArch64 object file's code with its own calls and branches filled in, and where `symbol` is in it."""
    with open(obj, "rb") as f:
        elf = ode_audit.parse_elf64(f.read())
    text = bytearray(elf["by_name"][".text"][0]["body"])
    by_index = {s["index"]: s for s in elf["symbols"]}
    for sec in elf["by_name"].get(".rela.text", []):
        for off in range(0, len(sec["body"]), 24):
            r_offset, r_info, r_addend = struct.unpack_from("<QQq", sec["body"], off)
            assert r_info & 0xFFFFFFFF in (282, 283), r_info                 # R_AARCH64_JUMP26, R_AARCH64_CALL26
            disp = (by_index[r_info >> 32]["value"] + r_addend - r_offset) >> 2
            word = struct.unpack_from("<I", text, r_offset)[0]
            struct.pack_into("<I", text, r_offset, (word & 0xFC000000) | (disp & 0x03FFFFFF))
    (entry,) = [s["value"] for s in elf["symbols"] if s["name"] == symbol]
    return bytes(text), entry


class Native:
    """Code with the task's entry, run on this machine through the task's harness: an object file for this
    machine's kind (`obj`), linked on Linux x86-64 and loaded as bytes on macOS."""

    def __init__(self, obj, td, tag="ref", defines=()):
        self.td, self.tag = td, tag
        exe = os.path.join(td, f"harness_{tag}")
        if IS_LINUX_X86:
            cmd, self.argv = [CC, "-O2", *defines, HARNESS, obj, "-o", exe], [exe]
        else:
            text, entry = text_and_entry(obj, "ode_" + TASK["expected_contract_id"])
            blob = os.path.join(td, f"text_{tag}.bin")
            with open(blob, "wb") as f:
                f.write(text)
            cmd, self.argv = [CC, "-O2", "-DNATIVE_JIT_BIN", *defines, HARNESS, "-o", exe], [exe, blob, str(entry)]
        subprocess.run(cmd, check=True, capture_output=True, text=True)

    def self_test(self):
        """(exit status, the last line) of the harness's own cases."""
        r = subprocess.run(self.argv, capture_output=True, text=True)
        lines = (r.stdout + r.stderr).strip().splitlines()
        return r.returncode, lines[-1] if lines else ""

    def run(self, blocks):
        """[(the 2048 bytes written, the result)] for blocks of 64 words."""
        inp, outp = os.path.join(self.td, f"in_{self.tag}.bin"), os.path.join(self.td, f"out_{self.tag}.bin")
        with open(inp, "wb") as f:
            for words in blocks:
                f.write(struct.pack("<64I", *words))
        subprocess.run(self.argv + ["--decode", inp, outp], check=True, capture_output=True, text=True)
        with open(outp, "rb") as f:
            data = f.read()
        assert len(data) == 2056 * len(blocks), (len(data), len(blocks))
        return [(data[2056 * k:2056 * k + 2048], struct.unpack_from("<Q", data, 2056 * k + 2048)[0]) for k in range(len(blocks))]

    def records(self, words):
        """The 128 records for these words (then `ret`), which must all be taken."""
        ((out, result),) = self.run([block(words)])
        assert result == 1, words
        return records(out)


# A decoder in C, written apart from the harness's and from the model; with MUTANT set, wrong in one way.
C_DECODER = r"""
#include <stdint.h>
#include <string.h>
#ifndef MUTANT
#define MUTANT 0
#endif
static int reg_of(uint32_t r) {
#if MUTANT == 1
    return r <= 3 ? (int)r : r <= 11 ? (int)r - 4 : 8;                   /* x4..x7 taken */
#else
    return r <= 3 ? (int)r : (r >= 8 && r <= 11) ? (int)r - 4 : 8;
#endif
}
static int cond_of(uint32_t c) {
#if MUTANT == 5
    return c == 3 ? 1 : c == 2 ? 0 : c == 9 ? 2 : c == 8 ? 3 : c == 0 ? 4 : 5;   /* lo and hs the other way */
#else
    return c == 3 ? 0 : c == 2 ? 1 : c == 9 ? 2 : c == 8 ? 3 : c == 0 ? 4 : 5;
#endif
}
static int target_of(int i, uint32_t field, int bits) {
    int64_t off = field, t;
    if (off >> (bits - 1)) off -= (int64_t)1 << bits;
#if MUTANT == 11
    if (off < 0) return 64;                                              /* no branch backwards */
#endif
    t = i + off;
#if MUTANT == 6
    return (t >= 0 && t <= 64) ? (int)t : 65;                            /* one past the end taken */
#else
    return (t >= 0 && t <= 63) ? (int)t : 64;
#endif
}
static int word(uint32_t w, int i, uint32_t r[8]) {
    uint32_t top11 = w >> 21, top10 = w >> 22, imm6 = (w >> 10) & 63;
    int d = reg_of(w & 31), n = reg_of((w >> 5) & 31), m = reg_of((w >> 16) & 31), t;
    memset(r, 0, 32);
    r[0] = 2;
    if (w == 0xD65F03C0u) { r[4] = 12; return 1; }
    if (w >> 26 == 5) {
        t = target_of(i, w & 0x03FFFFFFu, 26);
        if (t >= 64 + (MUTANT == 6)) return 0;
        r[4] = 11; r[7] = 2 * (uint32_t)t;
        return 1;
    }
#if MUTANT == 12
    if (w >> 24 == 84) {                                                 /* the bit that must be 0 not looked at */
#else
    if (w >> 24 == 84 && !(w & 16)) {
#endif
        t = target_of(i, (w >> 5) & 0x7FFFFu, 19);
        if (cond_of(w & 15) >= 5 || t >= 64 + (MUTANT == 6)) return 0;
        r[4] = 10; r[5] = (uint32_t)cond_of(w & 15);
#if MUTANT == 2
        r[7] = (uint32_t)t;                                              /* the instruction's number, not its record's */
#else
        r[7] = 2 * (uint32_t)t;
#endif
        return 1;
    }
    if (top11 == 1684) {
        if (d >= 8) return 0;
        r[4] = 1; r[5] = (uint32_t)d;
#if MUTANT == 8
        r[7] = (w >> 5) & 0xFFFu;                                        /* twelve bits of sixteen */
#else
        r[7] = (w >> 5) & 0xFFFFu;
#endif
        return 1;
    }
    if (top11 == 1360 && ((w >> 5) & 2047) == 31) {
        if (d >= 8 || m >= 8) return 0;
        r[4] = 2; r[5] = (uint32_t)d; r[6] = (uint32_t)m;
        return 1;
    }
    if ((top11 == 1112 || top11 == 1624) && imm6 == 0) {
        if (d >= 8 || n >= 8 || m >= 8) return 0;
#if MUTANT == 3
        if (d == m) return 0;                                            /* add x0, x0, x0 not taken */
#elif MUTANT != 4                                                        /* 4: the second source overwritten */
        if (d == m && d != n) return 0;
#endif
        r[1] = (uint32_t)d;
#if MUTANT != 7                                                          /* 7: the first record moves nothing in */
        r[2] = (uint32_t)n;
#endif
        r[4] = top11 == 1112 ? 3 : 5; r[5] = (uint32_t)d; r[6] = (uint32_t)m;
        return 1;
    }
    if (top10 == 580 || top10 == 836) {
        if (d >= 8 || n >= 8) return 0;
        r[1] = (uint32_t)d; r[2] = (uint32_t)n;
        r[4] = top10 == 580 ? 4 : 6; r[5] = (uint32_t)d; r[7] = (w >> 10) & 0xFFFu;
        return 1;
    }
#if MUTANT == 13
    if (top11 == 1880 && imm6 == 0) {                                    /* a `subs` with a destination taken for `cmp` */
#else
    if (top11 == 1880 && imm6 == 0 && (w & 31) == 31) {
#endif
        if (n >= 8 || m >= 8) return 0;
        r[4] = 8; r[5] = (uint32_t)n; r[6] = (uint32_t)m;
        return 1;
    }
    if (top10 == 964 && (w & 31) == 31) {
        if (n >= 8) return 0;
        r[4] = 9; r[5] = (uint32_t)n; r[7] = (w >> 10) & 0xFFFu;
        return 1;
    }
    return 0;
}
uint64_t ENTRY(uint8_t *out, const uint8_t *text, uint64_t n) {
    uint64_t all = 1;
    (void)n;
    for (int i = 0; i < 64; i++) {
        uint32_t w = (uint32_t)text[4 * i] | (uint32_t)text[4 * i + 1] << 8 | (uint32_t)text[4 * i + 2] << 16 | (uint32_t)text[4 * i + 3] << 24;
        uint32_t r[8];
        if (!word(w, i, r)) {
            all = 0;
#if MUTANT != 10                                                         /* 10: the first record of a word not taken says MOV_RR */
            memset(r, 0, 32);
#endif
        }
        for (int k = 0; k < 8; k++) {
            out[32 * i + 4 * k] = (uint8_t)r[k]; out[32 * i + 4 * k + 1] = (uint8_t)(r[k] >> 8);
            out[32 * i + 4 * k + 2] = (uint8_t)(r[k] >> 16); out[32 * i + 4 * k + 3] = (uint8_t)(r[k] >> 24);
        }
    }
#if MUTANT == 14
    out[2048] = 0;                                                       /* a byte past the end */
#endif
#if MUTANT == 9
    return 1;                                                            /* every block said to be taken */
#else
    return all;
#endif
}
"""
MUTANTS = 14


class Arm64DecodeTask(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_t8_")
        cls.packed = {}

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def reference(self, arch):
        if arch not in self.packed:
            self.packed[arch] = pack(arch, self.td)
        return self.packed[arch]

    def test_01_the_files_of_the_task_agree(self):
        with open(REFERENCE, encoding="utf-8") as f:
            ref = f.read()
        with open(HARNESS, encoding="utf-8") as f:
            harness = f.read()
        cid = TASK["expected_contract_id"]
        self.assertRegex(cid, r"^[a-z2-7]{52}$")
        self.assertNotIn("expected_contract_ids", TASK)                      # one contract for both machines
        # the header the coder is given: the reference's `use` line and the head of its entry function
        use = f'use spec = "{ode_unified.module_hash_file(os.path.join(ROOT, TASK["spec_file"]))}"  // {TASK["spec_basename"]}\n'
        self.assertTrue(ref.startswith(use), ref[:120])
        head = ref[ref.index(f"fn {ENTRY}("):]
        head = head[:head.index("\n{\n") + 1]
        self.assertEqual(TASK["contract_header"], use + "\n" + head)
        # the contract the header gives has the identifier the task names, for both machines
        parsed = ode_unified.parse_unified(ref, REFERENCE, c_abi_fn=ENTRY, stores=STORES)
        for arch in ARCHES:
            spec_text, _ = ode_unified.extract_spec(parsed, target_key=arch, src=REFERENCE)
            self.assertEqual(ode_canon.canonicalize(spec_text, ENTRY)["contract_id"], cid, arch)
            self.assertEqual(run_suite.expected_contract_id_for(TASK, arch), cid)
        # the harness calls the function by that identifier, and nothing else of that shape is in it
        self.assertEqual(set(re.findall(r"[a-z2-7]{52}", harness)), {cid})
        self.assertIn(f"ode_{cid}(", harness)
        # what the coder is given (the task, the Quickstart, the table, the specification) names no helper of
        # the reference, and has the specification file whole
        helpers = [h for h in re.findall(r"(?m)^fn (\w+)\(", ref) if h != ENTRY]
        self.assertEqual(len(helpers), 14)
        with open(os.path.join(ROOT, TASK["spec_file"]), encoding="utf-8") as f:
            spec_file = f.read()
        for arch in ARCHES:
            told = run_suite.build_initial_user_prompt(TASK, arch)
            self.assertIn(spec_file, told)
            self.assertIn(TASK["contract_header"], told)
            for helper in helpers:
                self.assertNotIn(helper, told, helper)

    def test_02_the_reference_is_shown_for_both_machines_with_one_contract(self):
        for arch in ARCHES:
            with self.subTest(arch=arch):
                _, res = self.reference(arch)
                self.assertEqual(res["verdict"], "shown", f"{arch}: {res}")
                self.assertEqual(res["contract_b32"], TASK["expected_contract_id"])
                self.assertEqual(res["symbol"], "ode_" + TASK["expected_contract_id"])
                for v in VERIFIERS:
                    self.assertTrue(res["verifiers"][v]["ok"], f"{arch}: {v}")

    def test_03_the_specification_says_what_the_model_says(self):
        # The specification file by itself: `decode(text)` and `all_ok(text)`, evaluated here.
        with open(os.path.join(ROOT, TASK["spec_file"]), encoding="utf-8") as f:
            spec = ode.Spec(f.read())
        decode, all_ok = ("call", "decode", [("name", "text")]), ("call", "all_ok", [("name", "text")])
        # ... which is what the contract of the task says the function writes and returns
        with open(REFERENCE, encoding="utf-8") as f:
            parsed = ode_unified.parse_unified(f.read(), REFERENCE, c_abi_fn=ENTRY, stores=STORES)
        contract = ode.Spec(ode_unified.extract_spec(parsed, target_key="x86_64", src=REFERENCE)[0]).contracts[ENTRY]
        self.assertEqual([name for name, _ in contract["args"]], ["out", "text", "n"])
        self.assertRegex(contract["returns"][1], r"^\w+__all_ok$")
        self.assertEqual(contract["returns"][2], [("name", "text")])
        (leaves,) = contract["leaves"]
        self.assertRegex(leaves["expr"][1], r"^\w+__decode$")
        self.assertEqual(leaves["expr"][2], [("name", "text")])
        blocks = [(name, block(real_words(name, self.td))) for name in REAL] + sample_blocks()
        kinds, taken, not_taken, by_op = set(), 0, 0, {}
        for what, words in blocks:
            env = {"text": list(struct.pack("<64I", *words))}
            want_out, want_ok = model(words)
            got_ok = spec.eval(ode.Numbers(), all_ok, env)
            got_out = bytes(spec.eval(ode.Numbers(), decode, env))
            self.assertEqual(got_ok, want_ok, what)
            if got_out != want_out:
                at = next(k for k in range(2048) if got_out[k] != want_out[k])
                self.fail(f"{what}: byte {at} (instruction {at // 32}, word 0x{words[at // 32]:08X}): "
                          f"the specification has {got_out[at]}, the model {want_out[at]}")
            kinds.add(what)
            for i, w in enumerate(words):
                two = model_word(w, i)
                taken, not_taken = taken + (two is not None), not_taken + (two is None)
                if two is not None:
                    by_op[two[1][0]] = by_op.get(two[1][0], 0) + 1
        # the cases are the ones meant: every form taken and not taken, and blocks of every kind
        self.assertEqual(kinds, set(REAL) | {"sixty-four ret", "sixty-four zeros", "registers", "three registers", "numbers",
                                             "branches", "conditions", "bits", "random"})
        self.assertEqual(sorted(by_op), sorted(FORMS))
        self.assertGreater(min(by_op.values()), 20, by_op)
        self.assertGreater(not_taken, 2000)
        self.assertGreater(taken, 2000)

    def test_04_by_hand_the_records_of_the_four_functions(self):
        for name, (_, want) in REAL.items():
            words = real_words(name, self.td)
            out, result = model(block(words))
            self.assertEqual(result, 1, name)
            got = records(out)
            self.assertEqual(got[:2 * len(words)], want, name)
            self.assertEqual(got[2 * len(words):], [NOTHING, (12, 0, 0, 0)] * (64 - len(words)), name)
        # ... and as a decoder gives them that writes a `MOV_RR` only where it is needed
        self.assertEqual(plain(REAL["add3_plus7"][1], 4),
                         [(2, 4, 0, 0), (3, 4, 1, 0), (3, 4, 2, 0), (2, 0, 4, 0), (4, 0, 0, 7), (12, 0, 0, 0)])
        self.assertEqual(plain(REAL["guarded_sub_dead"][1], 6),
                         [(8, 0, 1, 0), (10, 1, 0, 4), (1, 0, 0, 999), (12, 0, 0, 0), (5, 0, 1, 0), (12, 0, 0, 0)])
        self.assertEqual(plain(REAL["branch_both_live"][1], 10)[:2] + plain(REAL["branch_both_live"][1], 10)[9:11],
                         [(8, 0, 1, 0), (10, 1, 0, 9), (2, 4, 0, 0), (5, 4, 1, 0)])

    @unittest.skipUnless(HOST and CC, "runs the packed code on Linux x86-64 or on macOS on AArch64")
    def test_05_on_this_machine_the_code_does_what_the_model_says(self):
        obj, res = self.reference(HOST)
        self.assertEqual(res["verdict"], "shown")
        native = Native(obj, self.td)
        blocks = [(name, block(real_words(name, self.td))) for name in REAL] + sample_blocks(random_blocks=200)
        got = native.run([words for _, words in blocks])
        self.assertEqual(len(got), len(blocks))
        results = set()
        for (what, words), (out, result) in zip(blocks, got):
            want_out, want_ok = model(words)
            self.assertEqual(result, want_ok, what)
            self.assertEqual(out, want_out, what)
            results.add(result)
        self.assertEqual(results, {0, 1})
        self.assertGreater(len(blocks), 300)
        for name, (_, want) in REAL.items():
            words = real_words(name, self.td)
            self.assertEqual(native.records(words)[:2 * len(words)], want, name)
        # the task's harness, as it is built here and as the suite builds and runs it
        self.assertRegex(native.self_test()[1], r"^NATIVE_PASS (\d+)/\1$")
        self.assertEqual(native.self_test()[0], 0)
        status, detail = run_suite.run_native_test(run_suite.Path(obj), TASK, HOST, None, None)
        self.assertEqual(status, "pass", detail)
        self.assertRegex(detail, r"^NATIVE_PASS (\d+)/\1$")

    @unittest.skipUnless(IS_LINUX_X86 and CC, "links decoders written in C on Linux x86-64")
    def test_06_the_harness_fails_every_decoder_that_is_wrong_in_one_way(self):
        c_path = os.path.join(self.td, "decoder.c")
        with open(c_path, "w", encoding="utf-8") as f:
            f.write(C_DECODER)
        entry = "ode_" + TASK["expected_contract_id"]
        blocks = sample_blocks(random_blocks=40)
        verdicts = {}
        for k in range(MUTANTS + 1):
            obj = os.path.join(self.td, f"decoder_{k}.o")
            subprocess.run([CC, "-O1", "-c", f"-DMUTANT={k}", f"-DENTRY={entry}", c_path, "-o", obj], check=True, capture_output=True, text=True)
            native = Native(obj, self.td, tag=f"c{k}")
            status, last = native.self_test()
            verdicts[k] = (status, last.split(" ")[0])
            if k == 0:
                # the decoder that is right: the harness passes it, and it says what the model says
                self.assertEqual((status, last.split(" ")[0]), (0, "NATIVE_PASS"), last)
                for (what, words), (out, result) in zip(blocks, native.run([words for _, words in blocks])):
                    self.assertEqual((out, result), model(words), what)
            elif k != 14:
                # ... and each wrong one differs from the model on the cases here too
                got = native.run([words for _, words in blocks])
                self.assertTrue(any((out, result) != model(words) for (_, words), (out, result) in zip(blocks, got)), k)
        self.assertEqual(verdicts, {0: (0, "NATIVE_PASS"), **{k: (1, "NATIVE_FAIL") for k in range(1, MUTANTS + 1)}})


if __name__ == "__main__":
    unittest.main()
