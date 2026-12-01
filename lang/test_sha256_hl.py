"""The four SHA-256 instructions of AArch64, written in the high-level language.

`x := sha256h(x, y, wk)`, `x := sha256h2(x, y, wk)`, `x := sha256su0(x, y)` and `x := sha256su1(x, y, z)`
are each one instruction, and each changes its first operand where it is: so the variable assigned is
the one given first, and the copy of an old value is a statement of the writer's. What is tested:

- test_01: four rounds, and one step of the message schedule, lower to the instructions written here by
  hand, and give the bytes and the contract of the same function written as instructions;
- test_02: both are `shown` by the verifier in Lean and the one in Rust against the definitions of the
  SHA-256 task's specification, and so is one whole compression of a block;
- test_03: that specification's compression, evaluated here on padded messages, gives the digests
  `hashlib` gives (so what is shown is SHA-256), with round constants worked out here from the primes;
- test_04: a wrong operand is refused with a proof: the new `abcd` for the old one in `sha256h2`, the
  operands of `sha256su1` the other way round;
- test_05: what is no such instruction is refused where it is written, the refusal says what to write,
  and what it says is `shown`; on x86-64 the refusal names the instructions to write, and a block of
  them is `shown`;
- test_06: a `stack var` is loaded, changed and stored; an operand that is an expression costs its own
  instructions and no more;
- test_07: a source's own function of such a name is the one used;
- test_08: on an Apple arm64 machine the compression is run on padded messages of one and two blocks,
  against `hashlib`;
- test_09: programs of the four made at random on six variables (some with a variable in the frame, some
  with an operand that is an expression) are `shown` against definitions written here from FIPS 180-4,
  and with one operand made another variable they are refused with a proof. `ODE_SHA256_HL_PROGRAMS`
  says how many (12).
"""
import hashlib
import math
import os
import platform
import random
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if d not in sys.path:
        sys.path.insert(0, d)

import hl_ast
import ode
import ode_audit
import ode_unified

IS_MAC_ARM64 = platform.system() == "Darwin" and platform.machine() == "arm64"
TASKS = os.path.join(ROOT, "paper", "EXPERIMENTS", "tasks")
VERIFIERS = ("odeverify", "verify2")
NAMES = ("sha256h", "sha256h2", "sha256su0", "sha256su1")
N_PROGRAMS = int(os.environ.get("ODE_SHA256_HL_PROGRAMS", "12"))

USE = 'use spec = "wcnemo3me6sc6h3bhpmf643xiljll7sxguyi3eyguff6p36gx6yq"  // sha256_4way_spec.ode\n'

# Four rounds: `m` holds four words of the schedule, `k` their four constants.
ROUNDS4_DEF = USE + """\
def rounds4(s, m, k) {
    let r[0] = s
    let r[t + 1] = spec.sha256_round(r[t], m[t], k[t])
    r[4]
}
"""
ROUNDS4_HEAD = """\
fn f(out: 32 bytes, state: 32 bytes, m: 16 bytes, k: 16 bytes)
    requires disjoint(out, state, m, k, 1)
    ensures out = bytes_of(rounds4(words(state), words(m), words(k)))
"""
ROUNDS4 = ROUNDS4_DEF + ROUNDS4_HEAD + """\
for arm64 {
    var abcd: u32x4 := state.u32x4(0)
    var efgh: u32x4 := state.u32x4(16)
    let wk: u32x4 := m.u32x4(0) +% k.u32x4(0)
    let old: u32x4 := abcd
    abcd := sha256h(abcd, efgh, wk)
    efgh := sha256h2(efgh, old, wk)
    out.u32x4(0) := abcd
    out.u32x4(16) := efgh
}
"""
ROUNDS4_LINES = (
    "ldr q0, [x1, 0]", "ldr q1, [x1, 16]", "ldr q2, [x2, 0]", "ldr q31, [x3, 0]", "add v2.4s, v2.4s, v31.4s",
    "orr v3.16b, v0.16b, v0.16b", "sha256h q0, q1, v2.4s", "sha256h2 q1, q3, v2.4s",
    "str q0, [x0, 0]", "str q1, [x0, 16]", "ret",
)
ROUNDS4_BY_HAND = ROUNDS4_DEF + ROUNDS4_HEAD + """\
    stack 0
{
    for arm64 needs sha2 {
        ldr q0, [x1, 0]
        ldr q1, [x1, 16]
        ldr q2, [x2, 0]
        ldr q31, [x3, 0]
        add v2.4s, v2.4s, v31.4s
        mov v3.16b, v0.16b
        sha256h q0, q1, v2.4s
        sha256h2 q1, q3, v2.4s
        str q0, [x0, 0]
        str q1, [x0, 16]
        ret
    }
}
"""

# One step of the message schedule: the four words that follow sixteen.
NEXT4_DEF = USE + """\
def w16(w, t) { spec.sm_s1(w[t - 2]) + w[t - 7] + spec.sm_s0(w[t - 15]) + w[t - 16] }
def next4(w) {
    let a = w16(w, 16)
    let b = w16(w, 17)
    let c = w16(w ++ [a], 18)
    let d = w16(w ++ [a, b], 19)
    [a, b, c, d]
}
"""
NEXT4_HEAD = """\
fn f(out: 16 bytes, m: 64 bytes)
    requires disjoint(out, m, 1)
    ensures out = bytes_of(next4(words(m)))
"""
NEXT4 = NEXT4_DEF + NEXT4_HEAD + """\
for arm64 {
    var w0: u32x4 := m.u32x4(0)
    let w1: u32x4 := m.u32x4(16)
    let w2: u32x4 := m.u32x4(32)
    let w3: u32x4 := m.u32x4(48)
    w0 := sha256su0(w0, w1)
    w0 := sha256su1(w0, w2, w3)
    out.u32x4(0) := w0
}
"""
NEXT4_LINES = (
    "ldr q0, [x1, 0]", "ldr q1, [x1, 16]", "ldr q2, [x1, 32]", "ldr q3, [x1, 48]",
    "sha256su0 v0.4s, v1.4s", "sha256su1 v0.4s, v2.4s, v3.4s", "str q0, [x0, 0]", "ret",
)
NEXT4_BY_HAND = NEXT4_DEF + NEXT4_HEAD + """\
    stack 0
{
    for arm64 needs sha2 {
        ldr q0, [x1, 0]
        ldr q1, [x1, 16]
        ldr q2, [x1, 32]
        ldr q3, [x1, 48]
        sha256su0 v0.4s, v1.4s
        sha256su1 v0.4s, v2.4s, v3.4s
        str q0, [x0, 0]
        ret
    }
}
"""

# One whole compression of a block, against the task's own definition of it.
COMPRESS = USE + """\
inline fn rounds(var abcd: u32x4, var efgh: u32x4, wk: u32x4) {
    let old: u32x4 := abcd
    abcd := sha256h(abcd, efgh, wk)
    efgh := sha256h2(efgh, old, wk)
}
fn f(out: 32 bytes, state: 32 bytes, block: 64 bytes, k: 256 bytes)
    requires disjoint(out, state, block, k, 1)
    ensures out = bytes_of(spec.sha256_compress(words(state), words(block), words(k)))
for arm64 {
    let h0: u32x4 := state.u32x4(0)
    let h1: u32x4 := state.u32x4(16)
    var abcd: u32x4 := h0
    var efgh: u32x4 := h1
    var w0: u32x4 := block.u32x4(0)
    var w1: u32x4 := block.u32x4(16)
    var w2: u32x4 := block.u32x4(32)
    var w3: u32x4 := block.u32x4(48)
    rounds(abcd, efgh, w0 +% k.u32x4(0))
    rounds(abcd, efgh, w1 +% k.u32x4(16))
    rounds(abcd, efgh, w2 +% k.u32x4(32))
    rounds(abcd, efgh, w3 +% k.u32x4(48))
    for g in 0..3 unroll {
        w0 := sha256su0(w0, w1)
        w0 := sha256su1(w0, w2, w3)
        rounds(abcd, efgh, w0 +% k.u32x4(64 + 64 * g))
        w1 := sha256su0(w1, w2)
        w1 := sha256su1(w1, w3, w0)
        rounds(abcd, efgh, w1 +% k.u32x4(80 + 64 * g))
        w2 := sha256su0(w2, w3)
        w2 := sha256su1(w2, w0, w1)
        rounds(abcd, efgh, w2 +% k.u32x4(96 + 64 * g))
        w3 := sha256su0(w3, w0)
        w3 := sha256su1(w3, w1, w2)
        rounds(abcd, efgh, w3 +% k.u32x4(112 + 64 * g))
    }
    out.u32x4(0) := abcd +% h0
    out.u32x4(16) := efgh +% h1
}
"""

# The step of the schedule on x86-64, as instructions (`sha256msg1` is what `sha256su0` is on AArch64).
SU0_DEF = USE + "def su0(x, y) { [x[0] + spec.sm_s0(x[1]), x[1] + spec.sm_s0(x[2]), x[2] + spec.sm_s0(x[3]), x[3] + spec.sm_s0(y[0])] }\n"
SU0_HEAD = """\
fn f(out: 16 bytes, a: 16 bytes, b: 16 bytes)
    requires disjoint(out, a, b, 1)
    ensures out = bytes_of(su0(words(a), words(b)))
"""
SU0_X86_BY_HAND = SU0_DEF + SU0_HEAD + """\
    stack 0
{
    for x86_64 needs avx needs sha {
        vmovups xmm1, [rsi + 0]
        vmovups xmm2, [rdx + 0]
        sha256msg1 xmm1, xmm2
        vmovups [rdi + 0], xmm1
        ret
    }
}
"""
SU0_HL = SU0_DEF + SU0_HEAD + """\
for TARGET {
    var x: u32x4 := a.u32x4(0)
    let y: u32x4 := b.u32x4(0)
    x := sha256su0(x, y)
    out.u32x4(0) := x
}
"""


# What each of the four does, written from FIPS 180-4 (4.1.2, 6.2.2) with the task's small functions: the
# verifiers and the run of the code each have their own account of the instructions, and must agree with this.
OPS_DEF = USE + """\
def rnd(s, wk) {
    let t1 = s[7] + spec.big_s1(s[4]) + spec.ch(s[4], s[5], s[6]) + wk
    let t2 = spec.big_s0(s[0]) + spec.maj(s[0], s[1], s[2])
    [t1 + t2, s[0], s[1], s[2], s[3] + t1, s[4], s[5], s[6]]
}
def rnd4(abcd, efgh, wk) { rnd(rnd(rnd(rnd(abcd ++ efgh, wk[0]), wk[1]), wk[2]), wk[3]) }
def f_sha256h(x, y, wk) {
    let r = rnd4(x, y, wk)
    [r[i] for i in 0..4]
}
def f_sha256h2(x, y, wk) {
    let r = rnd4(y, x, wk)
    [r[i + 4] for i in 0..4]
}
def f_sha256su0(x, y) { [x[0] + spec.sm_s0(x[1]), x[1] + spec.sm_s0(x[2]), x[2] + spec.sm_s0(x[3]), x[3] + spec.sm_s0(y[0])] }
def f_sha256su1(x, y, z) {
    let a = x[0] + y[1] + spec.sm_s1(z[2])
    let b = x[1] + y[2] + spec.sm_s1(z[3])
    let c = x[2] + y[3] + spec.sm_s1(a)
    let d = x[3] + z[0] + spec.sm_s1(b)
    [a, b, c, d]
}
def f_xor(x, y) { [x[i] ^ y[i] for i in 0..4] }
"""
ARITY = {"sha256h": 3, "sha256h2": 3, "sha256su0": 2, "sha256su1": 3}
N_VARS = 6
STACK_AND_EXPRESSION = OPS_DEF + """\
def left(w) {
    let x = w[0..4]
    let y = w[4..8]
    let z = w[8..12]
    f_sha256su0(x, f_xor(y, z))
}
fn f(out: 16 bytes, inp: 48 bytes)
    requires disjoint(out, inp, 1)
    ensures out = bytes_of(left(words(inp)))
for arm64 {
    stack var x: u32x4 := inp.u32x4(0)
    let y: u32x4 := inp.u32x4(16)
    let z: u32x4 := inp.u32x4(32)
    x := sha256su0(x, y ^ z)
    out.u32x4(0) := x
}
"""


def gen_program(seed):
    """A program of the four on six variables, and the definition of what it leaves in them. Returns the
    source, its steps as [(name, target, operands)] and a function that gives the source with one operand
    of one step made another variable."""
    rng = random.Random(seed)
    on_stack = rng.randrange(N_VARS) if seed % 3 == 1 else None           # one variable in the frame
    steps = []
    for k in range(rng.randrange(4, 8)):
        name = NAMES[(seed + k) % 4] if k < 4 else rng.choice(NAMES)       # each of the four at least once
        while True:
            target = rng.randrange(N_VARS)
            rest = [rng.randrange(N_VARS) for _ in range(ARITY[name] - 1)]
            xor = rng.randrange(N_VARS) if (seed % 2 == 0 and k == 1) else None   # the last operand an expression
            # the variable in the frame at most once in a statement: each use of it takes one of the two
            # registers kept for such values (three uses are refused: test_06)
            if on_stack is None or ([target] + rest + [xor]).count(on_stack) <= 1:
                break
        steps.append((name, target, rest, xor))

    def source(steps):
        body, spec, cur = [], [], [f"v{i}" for i in range(N_VARS)]
        for i in range(N_VARS):
            body.append(f"    {'stack ' if i == on_stack else ''}var v{i}: u32x4 := inp.u32x4({16 * i})")
            spec.append(f"    let v{i} = w[{4 * i}..{4 * i + 4}]")
        for k, (name, target, rest, xor) in enumerate(steps):
            ops = [f"v{r}" for r in rest]
            defs = [cur[r] for r in rest]
            if xor is not None:
                ops[-1] = f"{ops[-1]} ^ v{xor}"
                defs[-1] = f"f_xor({defs[-1]}, {cur[xor]})"
            body.append(f"    v{target} := {name}(v{target}, {', '.join(ops)})")
            spec.append(f"    let s{k} = f_{name}({cur[target]}, {', '.join(defs)})")
            cur[target] = f"s{k}"
        for i in range(N_VARS):
            body.append(f"    out.u32x4({16 * i}) := v{i}")
        return (OPS_DEF + "def left(w) {\n" + "\n".join(spec) + "\n    " + " ++ ".join(cur) + "\n}\n"
                + f"fn f(out: {16 * N_VARS} bytes, inp: {16 * N_VARS} bytes)\n    requires disjoint(out, inp, 1)\n"
                + "    ensures out = bytes_of(left(words(inp)))\nfor arm64 {\n" + "\n".join(body) + "\n}\n")

    def changed():
        """The code with one operand another variable, against the definition as it was."""
        k = rng.randrange(len(steps))
        name, target, rest, xor = steps[k]
        j = rng.randrange(len(rest))
        other = list(rest)
        other[j] = (rest[j] + 1 + rng.randrange(N_VARS - 1)) % N_VARS
        good, bad = source(steps), source(steps[:k] + [(name, target, other, xor)] + steps[k + 1:])
        cut = good.index("fn f(")
        return good[:cut] + bad[bad.index("fn f("):]

    return source(steps), steps, changed


def primes(n):
    out, c = [], 2
    while len(out) < n:
        if all(c % p for p in out):
            out.append(c)
        c += 1
    return out


def icbrt(n):
    """The whole part of the cube root of n."""
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            return x
        x = y


# FIPS 180-4: the first 32 bits of the fractional parts of the cube roots of the first 64 primes, and of the
# square roots of the first 8.
K = [icbrt(p << 96) & 0xFFFFFFFF for p in primes(64)]
IV = [math.isqrt(p << 64) & 0xFFFFFFFF for p in primes(8)]
MESSAGES = (b"", b"abc", bytes(range(55)), bytes(range(56)), bytes((7 * i + 3) % 256 for i in range(119)))


def blocks_of(msg):
    """The padded message as blocks of sixteen words, each word written low byte first (as the task has them)."""
    padded = msg + b"\x80" + bytes((55 - len(msg)) % 64) + (8 * len(msg)).to_bytes(8, "big")
    assert len(padded) % 64 == 0
    return [struct.pack("<16I", *struct.unpack(">16I", padded[i:i + 64])) for i in range(0, len(padded), 64)]


def digest_words(msg):
    return struct.pack("<8I", *struct.unpack(">8I", hashlib.sha256(msg).digest()))


def lowered(src_text, arch="arm64"):
    """(instructions, added clauses, error) of `f` for `arch`."""
    parsed = ode_unified.parse_unified(src_text, src="<sha>", c_abi_fn="f", stores=(TASKS,))
    im = [fn for fn in parsed["fns"] if fn["name"] == "f"][0]["impls"][arch]
    return tuple(im["lines"]), tuple(im["extra_clauses"]), im.get("hl_err")


def text_of(elf_path):
    """The bytes of `.text` of an ELF object."""
    with open(elf_path, "rb") as f:
        b = f.read()
    e_shoff = struct.unpack_from("<Q", b, 40)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", b, 58)
    secs = [struct.unpack_from("<IIQQQQI", b, e_shoff + i * e_shentsize) for i in range(e_shnum)]
    shstr = secs[e_shstrndx][4]
    for sn, _, _, _, so, sz, _ in secs:
        if b[shstr + sn:b.index(0, shstr + sn)] == b".text":
            return b[so:so + sz]
    raise RuntimeError("no .text section")


class Sha256HlTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_sha256_hl_")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def pack(self, src_text, tag, arch="arm64"):
        src = os.path.join(self.td, f"{tag}.ode")
        with open(src, "w") as f:
            f.write(src_text)
        obj, proof = os.path.join(self.td, f"{tag}.o"), os.path.join(self.td, f"{tag}.proof")
        res = ode_audit.pack_verified(src, None, obj, proof, fn_name="f", target=arch, c_abi=True, verifier="both", stores=(TASKS,))
        return obj, res

    def assert_shown(self, src_text, tag, arch="arm64"):
        obj, res = self.pack(src_text, tag, arch)
        self.assertEqual(res["verdict"], "shown", f"{tag}: {res}")
        for v in VERIFIERS:
            self.assertTrue(res["verifiers"][v]["ok"], f"{tag}: {v}: {res['verifiers'][v]}")
        return obj, res

    def refusal(self, src_text, arch="arm64"):
        """What the compiler says of a source it does not lower."""
        with self.assertRaises(ode_unified.UnifiedErr) as ctx:
            lowered(src_text, arch)
        return str(ctx.exception)

    def test_01_one_instruction_each_and_the_bytes_of_the_same_written_by_hand(self):
        for tag, hl, by_hand, lines in (("rounds4", ROUNDS4, ROUNDS4_BY_HAND, ROUNDS4_LINES), ("next4", NEXT4, NEXT4_BY_HAND, NEXT4_LINES)):
            with self.subTest(tag):
                got, clauses, err = lowered(hl)
                self.assertIsNone(err)
                self.assertEqual(got, lines)
                self.assertEqual(clauses, ("needs sha2", "stack 0"))
                obj_hl, res_hl = self.assert_shown(hl, tag + "_hl")
                obj_hand, res_hand = self.assert_shown(by_hand, tag + "_by_hand")
                self.assertEqual(text_of(obj_hl), text_of(obj_hand))
                self.assertEqual(len(text_of(obj_hl)), 4 * len(lines))
                self.assertEqual(res_hl["contract_b32"], res_hand["contract_b32"])
        used = [l.split()[0] for l in ROUNDS4_LINES + NEXT4_LINES]
        self.assertEqual([used.count(n) for n in NAMES], [1, 1, 1, 1])
        self.assertEqual(hl_ast._IN_PLACE_VEC4, ARITY)
        self.assertTrue(set(NAMES) <= hl_ast._INTRINSICS and set(NAMES) <= hl_ast._VEC4_INTRINSICS)
        # the forms the Quickstart gives are the ones tested here; and it names `needs sha2` / `needs sha`
        with open(os.path.join(ROOT, "docs", "QUICKSTART.md"), encoding="utf-8") as f:
            quickstart = f.read()
        for form, src in (("abcd := sha256h(abcd, efgh, wk)", ROUNDS4), ("efgh := sha256h2(efgh, old, wk)", ROUNDS4), ("let old: u32x4 := abcd", ROUNDS4),
                          ("w0 := sha256su0(w0, w1)", NEXT4), ("w0 := sha256su1(w0, w2, w3)", NEXT4)):
            self.assertIn(f"`{form}`", quickstart)
            self.assertIn(f"    {form}\n", src)
        self.assertIn("needs sha2", quickstart)
        self.assertIn("needs sha", quickstart)

    def test_02_a_whole_compression_is_shown(self):
        got, clauses, err = lowered(COMPRESS)
        self.assertIsNone(err)
        self.assertEqual(clauses, ("needs sha2", "stack 0"))
        counts = {n: [l.split()[0] for l in got].count(n) for n in NAMES}
        self.assertEqual(counts, {"sha256h": 16, "sha256h2": 16, "sha256su0": 12, "sha256su1": 12})
        # 8 loads and copies at the start; a load, an add, a copy and the two instructions for each four
        # rounds; two for each step of the schedule; two adds, two stores and the return at the end
        self.assertEqual(len(got), 8 + 16 * 5 + 12 * 2 + 5)
        self.assert_shown(COMPRESS, "compress")

    def spec_of_compress(self):
        head = COMPRESS[COMPRESS.index("fn f("):COMPRESS.index("for arm64 {")]
        self.assertIn("ensures out = bytes_of(spec.sha256_compress(words(state), words(block), words(k)))", head)
        contract_alone = USE + head + "    stack 0\n{\n    for arm64 {\n        ret\n    }\n}\n"
        parsed = ode_unified.parse_unified(contract_alone, src="<sha>", c_abi_fn="f", stores=(TASKS,))
        spec_text, _ = ode_unified.extract_spec(parsed, target_key="arm64", src="<sha>")
        spec = ode.Spec(spec_text)
        return spec, spec.contracts["f"]["leaves"][0]["expr"]

    def test_03_the_specification_shown_against_gives_the_digests_of_hashlib(self):
        self.assertEqual((K[0], K[1], K[63], IV[0], IV[7]), (0x428A2F98, 0x71374491, 0xC67178F2, 0x6A09E667, 0x5BE0CD19))
        spec, expr = self.spec_of_compress()
        k_bytes = list(struct.pack("<64I", *K))
        seen = set()
        for msg in MESSAGES:
            state = list(struct.pack("<8I", *IV))
            blocks = blocks_of(msg)
            seen.add(len(blocks))
            for block in blocks:
                state = list(spec.eval(ode.Numbers(), expr, {"out": [0] * 32, "state": state, "block": list(block), "k": k_bytes}))
            self.assertEqual(bytes(state), digest_words(msg), f"a message of {len(msg)} bytes")
        self.assertEqual(seen, {1, 2})                                      # the state of a second block is not the first one's

    def test_04_a_wrong_operand_is_refused_with_a_proof(self):
        for tag, good, old, new, where in (
            ("new_abcd", ROUNDS4, "efgh := sha256h2(efgh, old, wk)", "efgh := sha256h2(efgh, abcd, wk)", "output `out[16]` (word 4, 4/8 words differ)"),
            ("su1_swapped", NEXT4, "w0 := sha256su1(w0, w2, w3)", "w0 := sha256su1(w0, w3, w2)", "output `out[0]` (word 0, 4/4 words differ)"),
        ):
            with self.subTest(tag):
                self.assertEqual(good.count(old), 1)
                with self.assertRaises(ode_audit.PackProofError) as ctx:
                    self.pack(good.replace(old, new), tag)
                reason = str(ctx.exception.reason)
                self.assertIn("refused with a proof: concrete execution disagrees with contract", reason)
                self.assertIn(where, reason)

    def test_05_what_is_no_such_instruction_is_refused_where_it_is_written(self):
        def rule(name, rest):
            return (f"`{name}` is one instruction that changes its first operand where it is: write `x := {name}(x, {rest})`, "
                    f"the variable assigned being the one given first (to keep the old value of `x`, copy it before: `let old: u32x4 := x`)")
        h, su0, su1 = "abcd := sha256h(abcd, efgh, wk)", "w0 := sha256su0(w0, w1)", "    w0 := sha256su1(w0, w2, w3)\n    out.u32x4(0) := w0\n"
        for good, old in ((ROUNDS4, h), (NEXT4, su0), (NEXT4, su1)):
            self.assertEqual(good.count(old), 1)
        cases = (
            ("bound by `let`", ROUNDS4, "    " + h + "\n", "    let n: u32x4 := sha256h(abcd, efgh, wk)\n", "line 15: " + rule("sha256h", "y, z")),
            ("bound by `let`, no type written", ROUNDS4, "    " + h + "\n", "    let n := sha256h(abcd, efgh, wk)\n", "line 15: " + rule("sha256h", "y, z")),
            ("another variable given first", ROUNDS4, h, "abcd := sha256h(old, efgh, wk)", "line 15: " + rule("sha256h", "y, z")),
            ("part of an expression", ROUNDS4, h, "abcd := wk ^ sha256h(abcd, efgh, wk)", "line 15: " + rule("sha256h", "y, z")),
            ("added to its variable", NEXT4, su0, "w0 +%= sha256su0(w0, w1)", "line 18: " + rule("sha256su0", "y")),
            ("stored at once", NEXT4, su1, "    out.u32x4(0) := sha256su1(w0, w2, w3)\n", "line 19: " + rule("sha256su1", "y, z")),
            ("two values for three", ROUNDS4, h, "abcd := sha256h(abcd, efgh)", "line 15: `sha256h` takes 3 `u32x4` values"),
            ("three values for two", NEXT4, su0, "w0 := sha256su0(w0, w1, w2)", "line 18: `sha256su0` takes 2 `u32x4` values"),
        )
        for tag, good, old, new, want in cases:
            with self.subTest(tag):
                self.assertEqual(good.count(old), 1)
                self.assertTrue(self.refusal(good.replace(old, new)).endswith(want), self.refusal(good.replace(old, new)))
        # what each refusal says to write is what ROUNDS4 and NEXT4 have: `shown` in test_01.
        # A name that is no operation (an instruction of x86-64, here): the refusal lists the four as they are written.
        err = self.refusal(NEXT4.replace(su0, "w0 := sha256msg1(w0, w1)"))
        self.assertIn("line 18: unknown vector intrinsic `sha256msg1`", err)
        self.assertIn("arm64 only: `rev32_16(v)`, `x := sha256h(x, y, wk)`, `x := sha256h2(x, y, wk)`, `x := sha256su0(x, y)`, `x := sha256su1(x, y, z)`;", err)
        # On x86-64 the refusal names the instructions of x86-64, and a block of them is shown.
        for name in NAMES:
            with self.subTest("x86_64", name=name):
                args = "x, y" if name == "sha256su0" else "x, y, y"
                err = self.refusal(SU0_HL.replace("TARGET", "x86_64").replace("x := sha256su0(x, y)", f"x := {name}({args})"), "x86_64")
                self.assertTrue(err.endswith(
                    f"line 9: `{name}` is an `arm64` instruction; x86-64 has `sha256rnds2`, `sha256msg1` and `sha256msg2`, "
                    f"which are written as instructions (`sha256rnds2` takes its third operand in `xmm0`)"), err)
        self.assertEqual(lowered(SU0_HL.replace("TARGET", "arm64"))[0][2], "sha256su0 v0.4s, v1.4s")
        self.assert_shown(SU0_HL.replace("TARGET", "arm64"), "su0_arm64")
        self.assert_shown(SU0_X86_BY_HAND, "su0_x86_by_hand", arch="x86_64")

    def test_06_a_stack_var_and_an_operand_that_is_an_expression(self):
        on_stack = NEXT4.replace("    var w0: u32x4 := m.u32x4(0)", "    stack var w0: u32x4 := m.u32x4(0)")
        self.assertNotEqual(on_stack, NEXT4)
        got, clauses, err = lowered(on_stack)
        self.assertIsNone(err)
        self.assertEqual(clauses, ("needs sha2", "stack 16"))
        self.assertEqual(got, (
            "sub sp, sp, 16", "ldr q31, [x1, 0]", "str q31, [sp, 0]", "ldr q0, [x1, 16]", "ldr q1, [x1, 32]", "ldr q2, [x1, 48]",
            "ldr q31, [sp, 0]", "sha256su0 v31.4s, v0.4s", "str q31, [sp, 0]",
            "ldr q31, [sp, 0]", "sha256su1 v31.4s, v1.4s, v2.4s", "str q31, [sp, 0]",
            "ldr q31, [sp, 0]", "str q31, [x0, 0]", "add sp, sp, 16", "ret"))
        self.assert_shown(on_stack, "next4_stack_var")
        # the variable assigned in the frame, and an operand that is an expression: one register for each
        got, clauses, err = lowered(STACK_AND_EXPRESSION)
        self.assertIsNone(err)
        self.assertEqual(got, (
            "sub sp, sp, 16", "ldr q31, [x1, 0]", "str q31, [sp, 0]", "ldr q0, [x1, 16]", "ldr q1, [x1, 32]",
            "ldr q31, [sp, 0]", "eor v30.16b, v0.16b, v1.16b", "sha256su0 v31.4s, v30.4s", "str q31, [sp, 0]",
            "ldr q31, [sp, 0]", "str q31, [x0, 0]", "add sp, sp, 16", "ret"))
        self.assert_shown(STACK_AND_EXPRESSION, "stack_and_expression")
        # three values in the frame in one statement: two registers are kept for such values, so it is refused,
        # and what the refusal says to do is shown
        deep = on_stack.replace("    let w2: u32x4", "    stack var w2: u32x4").replace("    let w3: u32x4", "    stack var w3: u32x4")
        self.assertEqual(deep.count("stack var"), 3)
        err = self.refusal(deep)
        self.assertTrue(err.endswith("line 19: vector expression too deeply nested for 2 scratch registers (v31, v30); "
                                     "bind an intermediate subexpression with `let tmp: u32x4 := ...`"), err)
        bound = deep.replace("    w0 := sha256su1(w0, w2, w3)\n", "    let tmp: u32x4 := w3\n    w0 := sha256su1(w0, w2, tmp)\n")
        self.assertNotEqual(bound, deep)
        self.assert_shown(bound, "next4_three_in_the_frame")
        # the sum of schedule words and constants written where it is used: a load, a load and an add, each time
        inline_wk = ROUNDS4.replace("    let wk: u32x4 := m.u32x4(0) +% k.u32x4(0)\n", "").replace(", wk)", ", m.u32x4(0) +% k.u32x4(0))")
        self.assertEqual(inline_wk.count("m.u32x4(0) +% k.u32x4(0)"), 2)
        got, _, err = lowered(inline_wk)
        self.assertIsNone(err)
        self.assertEqual(got, (
            "ldr q0, [x1, 0]", "ldr q1, [x1, 16]", "orr v2.16b, v0.16b, v0.16b",
            "ldr q31, [x2, 0]", "ldr q30, [x3, 0]", "add v31.4s, v31.4s, v30.4s", "sha256h q0, q1, v31.4s",
            "ldr q31, [x2, 0]", "ldr q30, [x3, 0]", "add v31.4s, v31.4s, v30.4s", "sha256h2 q1, q2, v31.4s",
            "str q0, [x0, 0]", "str q1, [x0, 16]", "ret"))
        self.assert_shown(inline_wk, "rounds4_wk_in_place")

    def test_07_a_function_of_the_source_with_such_a_name_is_the_one_used(self):
        mine = SU0_DEF.replace("def su0(x, y) {", "def xor4(x, y) { [x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2], x[3] ^ y[3]] }\ndef su0(x, y) {")
        inline = ("inline fn sha256su0(p: u32x4, q: u32x4) -> u32x4 {\n    return p ^ q\n}\n"
                  + SU0_HEAD.replace("su0(words(a), words(b))", "xor4(words(a), words(b))") + SU0_HL.split(SU0_HEAD)[1].replace("TARGET", "arm64"))
        got, _, err = lowered(mine + inline)
        self.assertIsNone(err)
        # (the function takes `p` by value and `x` is assigned: its copy, then the function's own `^`)
        self.assertEqual(got, ("ldr q0, [x1, 0]", "ldr q1, [x2, 0]", "orr v2.16b, v0.16b, v0.16b", "eor v0.16b, v2.16b, v1.16b", "str q0, [x0, 0]", "ret"))
        self.assert_shown(mine + inline, "own_inline_sha256su0")
        regular = ("fn sha256su0(p: u64, q: u64) -> u64\n    requires p <= 9, q <= 9\n    returns p + q\n    trace depends on p, q\n{\n    return p + q\n}\n"
                   + SU0_HEAD + SU0_HL.split(SU0_HEAD)[1].replace("TARGET", "arm64"))
        err = self.refusal(SU0_DEF + regular)
        self.assertTrue(err.endswith("`sha256su0` is a function: its call gives a number, and a `u32x4` is needed here"), err)

    def test_09_programs_of_the_four_made_at_random(self):
        seen = {n: 0 for n in NAMES}
        stack_vars = expressions = 0
        for seed in range(N_PROGRAMS):
            src, steps, changed = gen_program(seed)
            with self.subTest(seed=seed):
                got, _, err = lowered(src)
                self.assertIsNone(err, src)
                mnemonics = [l.split()[0] for l in got]
                for n in NAMES:                                              # one instruction for each use
                    self.assertEqual(mnemonics.count(n), [st[0] for st in steps].count(n), src)
                    seen[n] += mnemonics.count(n)
                stack_vars += "stack var" in src
                expressions += " ^ " in src.split("fn f(")[1]
                self.assert_shown(src, f"random_{seed}")
                bad = changed()
                self.assertNotEqual(bad, src)
                with self.assertRaises(ode_audit.PackProofError) as ctx:
                    self.pack(bad, f"random_{seed}_changed")
                self.assertTrue(str(ctx.exception.reason).startswith("refused with a proof: concrete execution disagrees with contract (output `out["),
                                str(ctx.exception.reason)[:300] + "\n" + bad)
        self.assertTrue(all(c >= N_PROGRAMS for c in seen.values()), seen)
        self.assertGreaterEqual(stack_vars, N_PROGRAMS // 3)
        self.assertGreaterEqual(expressions, N_PROGRAMS // 2)

    @unittest.skipUnless(IS_MAC_ARM64 and shutil.which("clang"), "runs the AArch64 code on an Apple arm64 machine")
    def test_08_native_digests_on_arm64(self):
        obj, res = self.pack(COMPRESS, "compress_native")
        self.assertEqual(res["verdict"], "shown")
        code = text_of(obj)
        bin_path = os.path.join(self.td, "compress.bin")
        with open(bin_path, "wb") as f:
            f.write(code)
        arrays = [f"static const uint8_t k[256] = {{{', '.join(map(str, struct.pack('<64I', *K)))}}};",
                  f"static const uint8_t iv[32] = {{{', '.join(map(str, struct.pack('<8I', *IV)))}}};"]
        checks = []
        for n, msg in enumerate(MESSAGES):
            blocks = blocks_of(msg)
            for j, block in enumerate(blocks):
                arrays.append(f"static const uint8_t m{n}_{j}[64] = {{{', '.join(map(str, block))}}};")
            arrays.append(f"static const uint8_t want{n}[32] = {{{', '.join(map(str, digest_words(msg)))}}};")
            checks.append("memcpy(s[0], iv, 32);")
            for j in range(len(blocks)):
                checks.append(f"fn(s[{(j + 1) % 2}], s[{j % 2}], m{n}_{j}, k);")
            checks.append(f"CHK(memcmp(s[{len(blocks) % 2}], want{n}, 32) == 0);")
        c_src = "\n".join([
            "#include <stdint.h>", "#include <stdio.h>", "#include <stdlib.h>", "#include <string.h>", "#include <sys/mman.h>",
            "#include <pthread.h>", "#include <libkern/OSCacheControl.h>",
            "typedef void (*compress_fn)(uint8_t *, const uint8_t *, const uint8_t *, const uint8_t *);",
            "static void *load_jit(const char *path, size_t n) {",
            "    uint8_t *tmp = (uint8_t *)malloc(n);", '    FILE *fp = fopen(path, "rb");',
            "    if (!tmp || !fp || fread(tmp, 1, n, fp) != n) exit(2);", "    fclose(fp);",
            "    void *p = mmap(NULL, (n + 4095) & ~4095ULL, PROT_READ|PROT_WRITE|PROT_EXEC, MAP_PRIVATE|MAP_ANON|MAP_JIT, -1, 0);",
            "    if (p == MAP_FAILED) exit(2);", "    pthread_jit_write_protect_np(0);", "    memcpy(p, tmp, n);",
            "    pthread_jit_write_protect_np(1);", "    sys_icache_invalidate(p, n);", "    free(tmp);", "    return p;", "}",
            '#define CHK(c) do { if (!(c)) { fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; } } while (0)',
            *arrays, "int main(void) {", "    static uint8_t s[2][32];",
            f'    compress_fn fn = (compress_fn)load_jit("{bin_path}", {len(code)});',
            *("    " + c for c in checks),
            f'    printf("sha256_hl_native: OK %d\\n", {len(MESSAGES)});', "    return 0;", "}", ""])
        c_path, exe = os.path.join(self.td, "run_native.c"), os.path.join(self.td, "run_native")
        with open(c_path, "w") as f:
            f.write(c_src)
        subprocess.run(["clang", "-O1", "-o", exe, c_path], check=True, capture_output=True, text=True)
        r = subprocess.run([exe], capture_output=True, text=True)
        self.assertEqual((r.returncode, r.stdout.strip()), (0, f"sha256_hl_native: OK {len(MESSAGES)}"), r.stderr)


if __name__ == "__main__":
    unittest.main()
