"""Scalar stack slots named at places (`slot`, `keep_slot`, `drop_slot`, `marked_frame`).

What is tested, on x86-64 and AArch64, by the verifier in Lean (`odeverify`) and the one in Rust
(`ode-verify2`), each alone:

- programs whose `stack var`s change in a loop, are named in `maintains`/`decreases`/`writes`/`join`,
  or hold a loaded value across a `join`, are `shown`;
- a slot written on one path only into a `join` is dropped there, a `u8` slot a loop writes keeps its
  range, a `check` names a slot, and (in a function written in instructions) a slot may depend, in the
  pass for `result depends on`, on what the result may not;
- tampered proofs are refused, each for the reason it is refused for;
- every change of one record of a place, a join or a check gets one verdict from both verifiers, and
  a change that gives a name twice, gives a register or a slot two names, or names a register the
  function's machine has none of, is refused by both for that;
- on Linux x86-64 the compiled code is run, and its results compared with ones computed here.
"""
import collections
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
if HERE not in sys.path:
    sys.path.insert(0, HERE)
if os.path.join(ROOT, "proof-core") not in sys.path:
    sys.path.insert(0, os.path.join(ROOT, "proof-core"))

import ode_audit
import odec
import prove
import statement

IS_LINUX_X86 = platform.system() == "Linux" and platform.machine() in ("x86_64", "amd64")
ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")
FRAME_RECORDS = ("slot", "keep_slot", "drop_slot", "marked_frame", "marked_frame_result")
X86_REGS = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]
ARM_REGS = ["x0", "x1", "x2", "x3", "sp", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15",
            "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28"]

SRC = """\
def sum_to(n) { if n == 0 then 0 else sum_to(n - 1) + n }

inline fn check_sum(a: u64, lim: u64) -> u64
    requires a == sum_to(lim)
{
    return a
}

fn sum_stack_loop(n: number) -> u64
    requires n <= 1000
    returns sum_to(n)
    trace depends on n
    stack 64
{
    stack var i: u64 := 0
    stack var acc: u64 := 0
    stack let lim: u64 := n
    while i < lim
        maintains i <= lim
        maintains acc == sum_to(i)
        maintains acc <= 1000 * i
        decreases lim - i
    {
        stack var step: u64 := 0
        if i == 0 {
            stack var branch_only: u64 := 7
            step := 1
        } else {
            step := i + 1
        }
        join maintains step == i + 1
        acc := acc + step
        i := i + 1
    }
    return check_sum(acc, lim)
}

def ct_acc(a, at, n, s) { if at == n then s else ct_acc(a, at + 1, n, s + a[at]) }

fn ct_stack_loop(a: n bytes, n: number) -> u64
    requires n <= 256
    returns ct_acc(a, 0, n, 0)
    trace depends on n
    stack 64
{
    stack var acc: u64 := 0
    for i in 0..n
        maintains ct_acc(a, 0, n, 0) == ct_acc(a, i, n, acc)
        maintains acc <= 255 * i
    {
        acc := acc + a[i]
    }
    return acc
}

// A slot the loop overwrites, which no clause names: a place that kept it would be wrong.
fn sv_keep_loop(n: u64) -> u64
    requires n <= 10
    returns n
    trace depends on n
    stack 64
{
    stack var tmp: u64 := 0
    var i: u64 := 0
    while i < n
        maintains 0 <= i, i <= n
        decreases n - i
    {
        tmp := i + 1
        i += 1
    }
    return i
}

// A slot that holds a loaded byte (a value newer than the join's scope), which no clause names,
// read after the `join`.
fn join_load(b: n bytes, n: number, x: number) -> u64
    requires n == 4, x <= 100
    returns x
    trace depends on b, n, x
    stack 64
{
    stack var d: u64 := b[0]
    var r: u64 := x
    if x == 1 { r := 1 } else { r := x }
    join maintains r == x
    if d == 1 { r := r }
    return r
}

// A slot that holds 5 on one path into the `join` and 7 on the other, which no clause names and
// nothing reads: a join that kept it would be wrong, and the proof's steps are the same either way.
fn join_two(x: number) -> u64
    requires x <= 100
    returns x
    trace depends on x
    stack 64
{
    stack var t: u64 := 0
    var r: u64 := x
    if x == 1 {
        t := 5
        r := 1
    } else {
        t := 7
        r := x
    }
    join maintains r == x
    return r
}

def inc_bytes(src) {
    [ (src[j] + 1) % 256 for j in 0..64 ]
}

// A `writes` clause whose bound is a stack variable.
fn sv_writes(out: 64 bytes, src: n bytes, n: u64) -> u64
    requires disjoint(out, src, 1)
    requires 64 <= n, n <= 64
    ensures out = inc_bytes(src)
    returns 1
    trace depends on n
    stack 64
{
    stack var i: u64 := 0
    while i < 64
        maintains i <= 64
        writes out[.. i] = inc_bytes(src)
        decreases 64 - i
    {
        out[i] := (src[i] + 1) & 255
        i := i + 1
    }
    return 1
}

// A slot written on one path only into the `join` (in the first branch, then in the second).
fn join_branch_then(x: number) -> u64
    requires x <= 100
    returns x
    trace depends on x
    stack 64
{
    var r: u64 := x
    if x == 1 {
        stack var bo: u64 := 7
        r := bo - 6
    } else {
        r := x
    }
    join maintains r == x
    return r
}

fn join_branch_else(x: number) -> u64
    requires x <= 100
    returns x
    trace depends on x
    stack 64
{
    var r: u64 := x
    if x != 1 {
        r := x
    } else {
        stack var bo: u64 := 7
        r := bo - 6
    }
    join maintains r == x
    return r
}

// A byte variable that a loop writes: at the loop's place it is a number again, and the place says
// it is at most 255 (without which `acc <= 255 * i` is not kept). Once in a slot, once in a register.
fn u8_carry_stack(a: n bytes, n: number) -> u64
    requires n <= 16
    returns ct_acc(a, 0, n, 0)
    trace depends on a, n
    stack 64
{
    stack var b: u8 := 0
    var acc: u64 := 0
    for i in 0..n
        maintains ct_acc(a, 0, n, 0) == ct_acc(a, i, n, acc + b)
        maintains acc <= 255 * i
    {
        acc := acc + b
        b := a[i]
    }
    return acc + b
}

fn u8_carry_reg(a: n bytes, n: number) -> u64
    requires n <= 16
    returns ct_acc(a, 0, n, 0)
    trace depends on a, n
    stack 64
{
    var b: u8 := 0
    var acc: u64 := 0
    for i in 0..n
        maintains ct_acc(a, 0, n, 0) == ct_acc(a, i, n, acc + b)
        maintains acc <= 255 * i
    {
        acc := acc + b
        b := a[i]
    }
    return acc + b
}

// A `check` (the `requires` of an inlined function whose parameter is the caller's variable) that
// names a stack slot.
inline fn bump_checked(var a: u64, lim: u64)
    requires a == sum_to(lim)
{
    a := a + 0
}

fn check_names_slot(n: number) -> u64
    requires n <= 3
    returns sum_to(n)
    trace depends on n
    stack 64
{
    stack var i: u64 := 0
    stack var acc: u64 := 0
    while i < n
        maintains i <= n
        maintains acc == sum_to(i)
        maintains acc <= 3 * i
        decreases n - i
    {
        i := i + 1
        acc := acc + i
    }
    bump_checked(acc, i)
    return acc
}
"""

FNS = ("sum_stack_loop", "ct_stack_loop", "sv_keep_loop", "join_load", "join_two", "sv_writes",
       "join_branch_then", "join_branch_else", "u8_carry_stack", "u8_carry_reg", "check_names_slot")

# Written in instructions (x86-64): two slots, one the OR of the bytes of `a`, one of the bytes of `b`;
# the first is returned. The trace may depend on neither run, the result on `a` alone: so both slots
# are marked in the pass for the trace, and the slot of `b` alone in the pass for the result.
TWO_ORS = """target x86_64
fn two_ors as "t_two_ors" {
  sub rsp, 16
  xor ecx, ecx
  xor r9d, r9d
  mov qword ptr [rsp + 0], r9
  mov qword ptr [rsp + 8], r9
  place {
    name i = rcx
    slot s_a = -16
    slot s_b = -8
    fact i <= n
    decreases n - i
  }
@loop:
  cmp rcx, rdx
  jae @end
  mov r8, rdi
  add r8, rcx
  movzx eax, byte ptr [r8 + 0]
  mov r9, qword ptr [rsp + 0]
  or r9, rax
  mov qword ptr [rsp + 0], r9
  mov r8, rsi
  add r8, rcx
  movzx eax, byte ptr [r8 + 0]
  mov r9, qword ptr [rsp + 8]
  or r9, rax
  mov qword ptr [rsp + 8], r9
  add rcx, 1
  jmp @loop
@end:
  mov rax, qword ptr [rsp + 0]
  add rsp, 16
  ret
}
"""
TWO_ORS_CONTRACT = """
contract t_two_ors(a: n bytes, b: n bytes, n: number) {
    returns r
    trace depends on n
    result depends on a
    stack 16
}
"""


def _blocks(text):
    """The lines of a `.proof`, and its place, join and check blocks as (kind, first line, line past the last)."""
    lines, found, cur = text.split("\n"), [], None
    for i, line in enumerate(lines):
        word = line.split(" ")[0]
        if word in ("place", "join", "check"):
            if cur:
                found.append((cur[0], cur[1], i))
            cur = (word, i)
        elif word in ("t", "r", "s", "q", "p", "k", "for") and cur:
            found.append((cur[0], cur[1], i))
            cur = None
    return lines, found


def _slot_of(text, kind, name):
    """(block, offset) of the first `slot NAME OFF` in a block of that kind."""
    lines, found = _blocks(text)
    for k, a, b in found:
        if k == kind:
            for line in lines[a:b]:
                m = re.fullmatch(rf"slot {name} (-?\d+)", line)
                if m:
                    return (k, a, b), int(m.group(1))
    raise AssertionError(f"no `slot {name}` in a {kind} of:\n{text[:600]}")


def _with_line_added(text, block, line):
    lines = text.split("\n")
    return "\n".join(lines[:block[2]] + [line] + lines[block[2]:])


class PlaceFrameVarsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_frame_vars_")
        cls.src = os.path.join(cls.td, "fv.ode")
        with open(cls.src, "w") as f:
            f.write(SRC)
        cls.packed = {}

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def pack(self, fn, arch):
        """(the object file, the proof's text, the result) of `fn`, shown by both verifiers; packed once."""
        if (fn, arch) not in self.packed:
            obj = os.path.join(self.td, f"{fn}_{arch}.o")
            proof = os.path.join(self.td, f"{fn}_{arch}.proof")
            res = ode_audit.pack_verified(self.src, out_obj=obj, out_proof=proof, fn_name=fn, target=arch, verifier="both")
            self.assertEqual(res["verdict"], "shown", f"{fn} ({arch}): {res}")
            self.assertEqual(sorted(res["verifiers"]), sorted(VERIFIERS))
            with open(proof) as f:
                self.packed[(fn, arch)] = (obj, f.read(), res)
        return self.packed[(fn, arch)]

    def audit(self, obj, proof_text):
        """{verifier: (verdict, what it said)} for a proof given as text, each verifier alone."""
        path = os.path.join(self.td, "candidate.proof")
        with open(path, "w") as f:
            f.write(proof_text)
        said = {}
        for v in VERIFIERS:
            aud = ode_audit.audit_binary(obj, proof_path=path, verifier=v)
            said[v] = (aud["verdict"], str(aud.get("verifier_output")))
        return said

    def refused_for(self, obj, proof_text, tag, reasons):
        said = self.audit(obj, proof_text)
        for v in VERIFIERS:
            self.assertEqual(said[v][0], "refused", f"{tag}: {v} says {said[v][0]}")
            self.assertIn(reasons[v], said[v][1], f"{tag}: {v} refused for another reason")

    def test_01_sum_stack_loop_dual_arch_and_dual_verifier(self):
        symbols = {}
        for arch in ARCHES:
            _, text, res = self.pack("sum_stack_loop", arch)
            symbols[arch] = res["symbol"]
            self.assertIn("slot ode_s_i ", text)
            self.assertIn("slot ode_s_acc ", text)
            # The loop keeps `lim`, which it does not write, and lets `i` and `acc` change.
            block, lim = _slot_of(text, "place", "ode_s_lim")
            _, i_off = _slot_of(text, "place", "ode_s_i")
            kept = [int(x) for l in text.split("\n")[block[1]:block[2]] if l.startswith("keep_slot ") for x in l.split(" ")[1:]]
            self.assertIn(lim, kept)
            self.assertNotIn(i_off, kept)
        self.assertEqual(symbols["x86_64"], symbols["arm64"])

    def test_02_ct_stack_loop_marked_frame_dual_arch_and_dual_verifier(self):
        symbols = {}
        for arch in ARCHES:
            _, text, res = self.pack("ct_stack_loop", arch)
            symbols[arch] = res["symbol"]
            _, acc = _slot_of(text, "place", "ode_s_acc")
            self.assertIn(f"marked_frame {acc}", text)
        self.assertEqual(symbols["x86_64"], symbols["arm64"])

    def test_03_tampered_frame_proofs_refused_by_both_lean_and_rust(self):
        same = lambda reason: {v: reason for v in VERIFIERS}
        for arch in ARCHES:
            # 1. A place names a stack slot that was never written.
            obj, text, _ = self.pack("sum_stack_loop", arch)
            bad = re.sub(r"slot ode_s_i -?\d+", "slot ode_s_i -1024", text, count=1)
            self.assertNotEqual(bad, text)
            self.refused_for(obj, bad, f"never written ({arch})", {
                "odeverify": "have initialized stack slots", "verify2": "invalid keep/name/slot/cell clause"})

            # 2. A loop place says it keeps a slot that the loop body overwrites.
            obj, text, _ = self.pack("sv_keep_loop", arch)
            block, off = _slot_of(text, "place", "ode_s_tmp")
            self.refused_for(obj, _with_line_added(text, block, f"keep_slot {off}"), f"loop keeps ({arch})",
                             same(f"stack slot {off} does not hold what it held on first coming there"))

            # 3. A slot that depends on bytes kept out of the trace loses its mark.
            obj, text, _ = self.pack("ct_stack_loop", arch)
            bad = re.sub(r"(?m)^marked_frame .*\n", "", text)
            self.assertNotEqual(bad, text)
            self.refused_for(obj, bad, f"mark removed ({arch})", same("may depend on values kept out of the trace"))

            # 4. A join says it keeps a slot that holds 5 on one path into it and 7 on the other.
            obj, text, _ = self.pack("join_two", arch)
            block, off = _slot_of(text, "join", "ode_s_t")
            self.refused_for(obj, _with_line_added(text, block, f"keep_slot {off}"), f"join keeps two values ({arch})", {
                "odeverify": f"stack slot {off} does not hold what it held on first coming there",
                "verify2": f"stack slot {off} does not match first arrival"})

            # 5. A join says it keeps a slot whose value is newer than the join's scope (a loaded byte).
            obj, text, _ = self.pack("join_load", arch)
            block, off = _slot_of(text, "join", "ode_s_d")
            self.refused_for(obj, _with_line_added(text, block, f"keep_slot {off}"), f"join keeps a newer value ({arch})",
                             same("depends on a value not in scope"))

            # Each proof as it was written passes the same route (a proof file apart, each verifier alone).
            for fn in ("sum_stack_loop", "sv_keep_loop", "ct_stack_loop", "join_two", "join_load"):
                obj, text, _ = self.pack(fn, arch)
                self.assertEqual({v: s[0] for v, s in self.audit(obj, text).items()}, {v: "shown" for v in VERIFIERS}, fn)

    def test_04_slots_no_clause_names_and_writes_bound(self):
        symbols = collections.defaultdict(dict)
        for arch in ARCHES:
            for fn in ("join_load", "join_two", "sv_keep_loop", "sv_writes"):
                symbols[fn][arch] = self.pack(fn, arch)[2]["symbol"]
            # The join names the slot although no clause does, and does not keep it: which path the
            # prover took (it let go of the slot; had it dropped the slot, the read after the join
            # would have been refused).
            for fn, name in (("join_load", "ode_s_d"), ("join_two", "ode_s_t")):
                text = self.pack(fn, arch)[1]
                block, off = _slot_of(text, "join", name)
                body = text.split("\n")[block[1]:block[2]]
                self.assertFalse([l for l in body if l.startswith("keep_slot ") and str(off) in l.split(" ")[1:]], body)
                self.assertFalse([l for l in body if l.startswith("drop_slot ")], body)
            self.assertIn("wrote_pre", self.pack("sv_writes", arch)[1])
            self.assertIn("(name ode_s_i)", [l for l in self.pack("sv_writes", arch)[1].split("\n") if l.startswith("wrote_pre")][0])
        for fn, by_arch in symbols.items():
            self.assertEqual(by_arch["x86_64"], by_arch["arm64"], fn)

    def test_07_dropped_slot_u8_range_and_check_slot(self):
        for arch in ARCHES:
            # A slot written on one path only: the join drops it (which the prover found; no source says so).
            for fn in ("join_branch_then", "join_branch_else"):
                obj, text, _ = self.pack(fn, arch)
                lines, found = _blocks(text)
                joins = [lines[a:b] for k, a, b in found if k == "join"]
                self.assertEqual(len(joins), 1, text[:300])
                drops = [l for l in joins[0] if l.startswith("drop_slot ")]
                self.assertEqual(len(drops), 1, joins[0])
                # ... and without the record both verifiers refuse the proof.
                bad = "\n".join(l for l in lines if l != drops[0])
                off = drops[0].split(" ")[1]
                self.refused_for(obj, bad, f"{fn}: not dropped ({arch})", {
                    "odeverify": f"stack slot {off} does not hold what it held on first coming there",
                    "verify2": f"stack slot {off} does not match first arrival"})
            # A byte in a slot that the loop writes: the place gives it its range back.
            text = self.pack("u8_carry_stack", arch)[1]
            self.assertIn("fact (bin <= (name ode_s_b) (num 255))", text)
            self.assertIn("fact (bin <= (num 0) (name ode_s_b))", text)
            self.pack("u8_carry_reg", arch)
            # A check that names a slot.
            lines, found = _blocks(self.pack("check_names_slot", arch)[1])
            checks = [lines[a:b] for k, a, b in found if k == "check"]
            self.assertTrue(any(any(l.startswith("slot ode_s_acc ") for l in c) for c in checks), checks)

    def test_08_slot_marked_for_the_result_pass(self):
        """`marked_frame_result`: in a function written in instructions, whose result may depend on `a` and
        not on `b`, the slot that gathers the bytes of `b` is marked in the pass for the result."""
        exes = {"odeverify": [os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeverify")],
                "verify2": [os.path.join(ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2")]}
        table = os.path.join(ROOT, "core", "x86.tab")
        src = os.path.join(self.td, "two_ors.ode")
        with open(src, "w") as f:
            f.write(TWO_ORS)
        info = odec.compile_info(src, "two_ors")
        sym = info["symbol"]
        obj = os.path.join(self.td, sym + ".o")
        with open(obj, "wb") as f:
            f.write(info["elf"])
        st, pf = os.path.join(self.td, "two_ors.statement"), os.path.join(self.td, "two_ors.proof")
        prove.prove(TWO_ORS_CONTRACT, [(obj, sym, info["places"][sym])], st, pf)
        with open(pf) as f:
            text = f.read()
        self.assertIn("marked_frame_result -8\n", text)                      # the slot of `b`, and not the slot of `a`
        self.assertRegex(text, r"(?m)^marked_frame (-8 -16|-16 -8)$")        # both, for the trace

        def said(proof_text, statement_path=st):
            path = os.path.join(self.td, "two_ors_candidate.proof")
            with open(path, "w") as f:
                f.write(proof_text)
            out = {}
            for v, exe in exes.items():
                r = subprocess.run(exe + [table, statement_path, path], capture_output=True, text=True)
                out[v] = (r.returncode, r.stdout + r.stderr)
            return out

        for v, (rc, out) in said(text).items():
            self.assertEqual((rc, "shown" in out), (0, True), f"{v}: {out}")
        without = lambda rec: "\n".join(l for l in text.split("\n") if not l.startswith(rec + " "))
        for v, (rc, out) in said(without("marked_frame_result")).items():
            self.assertEqual(rc, 1, f"{v}: {out}")
            self.assertIn("for `result depends on`", out, v)
            self.assertIn("stack slot -8 may depend on values kept out of the trace", out, v)
        for v, (rc, out) in said(without("marked_frame")).items():
            self.assertEqual(rc, 1, f"{v}: {out}")
            self.assertNotIn("for `result depends on`", out, v)
            self.assertIn("may depend on values kept out of the trace", out, v)
        # A register is said by the name it has on the function's machine, in these records too
        # (AArch64's x9 has the number of r9): each verifier refuses the other machine's name.
        for record in ("marked r9", "marked_result r9"):
            self.assertIn(record + "\n", text)
            for v, (rc, out) in said(text.replace(record + "\n", record.replace("r9", "x9") + "\n")).items():
                self.assertNotEqual(rc, 0, f"{v}: {out}")       # (odeverify ends with 2 for what its reader refuses)
                self.assertIn("no register x9 on x86-64", out, f"{v}, {record}")
        for v, (rc, out) in said(text + "clear 0 x9 (num 0)\n").items():
            self.assertNotEqual(rc, 0, f"{v}: {out}")
            self.assertIn("no register x9 on x86-64", out, v)
        # The same code against a contract whose result may depend on `b` alone: the slot of `a`,
        # which is returned, may not reach the result, and no proof is found.
        wrong = TWO_ORS_CONTRACT.replace("result depends on a", "result depends on b")
        with self.assertRaises(SystemExit) as cm:
            prove.prove(wrong, [(obj, sym, info["places"][sym])], os.path.join(self.td, "w.statement"), os.path.join(self.td, "w.proof"))
        self.assertIn("the returned value may depend on values kept out of the trace", str(cm.exception))
        # Each verifier alone on that: the statement of the wrong contract, with a proof that marks both
        # slots for the result pass (so that the loop passes): what is read from the slot of `a` and
        # returned is refused at the return.
        st_wrong = os.path.join(self.td, "two_ors_wrong.statement")
        with open(st_wrong, "w") as f:
            f.write("\n".join(statement.statement(wrong, [(obj, sym)])) + "\n")
        both_marked = text.replace("marked_frame_result -8\n", "marked_frame_result -8 -16\n")
        self.assertNotEqual(both_marked, text)
        for v, (rc, out) in said(both_marked, st_wrong).items():
            self.assertEqual(rc, 1, f"{v}: {out}")
            self.assertIn("for `result depends on`", out, v)
            self.assertIn("the returned value may depend on values kept out of the trace", out, v)

    def test_09_no_two_variables_get_one_name_at_a_place(self):
        # A variable declared again (the compiler's `q$1`) beside a variable `q_1`: each has a name of its
        # own at the place. (With `$` written `_` both were `ode_s_q_1`, and the fact of one was read of
        # the other's slot.)
        src = os.path.join(self.td, "apart.ode")
        with open(src, "w") as f:
            f.write("""\
fn slot_names_apart(n: number) -> u64
    requires n <= 3
    returns n + 5
    trace depends on n
    stack 64
{
    stack var q_1: u64 := 2
    stack var q: u64 := 0
    stack var q: u64 := 3
    var i: u64 := 0
    while i < n
        maintains i <= n, q_1 == 2, q == 3
        decreases n - i
    {
        i := i + 1
    }
    return i + q_1 + q
}
""")
        for arch in ARCHES:
            proof = os.path.join(self.td, f"apart_{arch}.proof")
            res = ode_audit.pack_verified(src, out_obj=os.path.join(self.td, f"apart_{arch}.o"), out_proof=proof,
                                          fn_name="slot_names_apart", target=arch, verifier="both")
            self.assertEqual(res["verdict"], "shown", f"slot_names_apart ({arch}): {res}")
            with open(proof) as f:
                lines, found = _blocks(f.read())
            names = [l.split(" ")[1] for k, a, b in found if k == "place" for l in lines[a:b] if l.startswith("slot ")]
            self.assertEqual(sorted(names), ["ode_r1_q", "ode_s_q_1"], names)

    def test_10_a_place_or_check_of_a_source_says_a_name_once(self):
        # The compiler says the line (the verifiers would refuse the proof, and could not say it).
        def compiled(change):
            path = os.path.join(self.td, "two_ors_changed.ode")
            with open(path, "w") as f:
                f.write(change(TWO_ORS))
            return odec.compile_info(path, "two_ors")
        self.assertEqual(compiled(lambda t: t)["symbol"], "t_two_ors")
        add = lambda line: lambda t: t.replace("    fact i <= n\n", f"    {line}\n    fact i <= n\n")
        check = lambda body: lambda t: t.replace("@loop:\n", "@loop:\n  check {\n" + "".join(f"    {l}\n" for l in body) + "  }\n")
        for change, why in [
            (add("name i = r11"), "line 12: a place gives the name `i` twice"),
            (add("slot i = -24"), "line 12: a place gives the name `i` twice"),
            (add("name s_a = r11"), "line 12: a place gives the name `s_a` twice"),
            (add("slot s_a = -24"), "line 12: a place gives the name `s_a` twice"),
            (add("name j = rcx"), "line 12: a place gives register `rcx` two names (`i` and `j`)"),
            (add("slot s_c = -16"), "line 12: a place gives stack slot -16 two names (`s_a` and `s_c`)"),
            (check(["name k = rcx", "name k = rdx", "fact k <= n"]), "line 18: a check gives the name `k` twice"),
            (check(["name k = rcx", "slot k = -16", "fact k <= n"]), "line 18: a check gives the name `k` twice"),
            (check(["name k = rcx", "name m = rcx", "fact k <= n"]), "line 18: a check gives register `rcx` two names (`k` and `m`)"),
            (check(["slot k = -16", "slot m = -16", "fact k <= n"]), "line 18: a check gives stack slot -16 two names (`k` and `m`)"),
        ]:
            with self.assertRaises(SystemExit) as cm:
                compiled(change)
            self.assertIn(why, str(cm.exception))
        # (one more name, for a register and a slot that have none: compiled)
        compiled(add("name j = r11"))
        compiled(add("slot s_c = -24"))
        compiled(check(["name k = rcx", "slot m = -16", "fact k <= n"]))

    def mutants(self, text, arch):
        """Every proof that differs from `text` in one record of one block: (the block's kind, what was
        changed, the proof, why both verifiers must refuse it or None). The last is given where the change
        breaks a rule of the records themselves: in a place or a check a name is given once, a register
        or a stack slot is given one name, and a register is one of the function's machine."""
        lines, found = _blocks(text)
        mine, theirs = (X86_REGS, ARM_REGS) if arch == "x86_64" else (ARM_REGS, X86_REGS)
        out = []
        for kind, a, b in found:
            body = lines[a + 1:b]
            where = f"{kind} {lines[a].split(' ')[1]}"
            put = lambda new, what, why=None: out.append((kind, f"{where}: {what}", "\n".join(lines[:a + 1] + new + lines[b:]), why))
            named = [(l.split(" ")[1], int(l.split(" ")[2])) for l in body if l.startswith("slot ")]
            regs = [(l.split(" ")[1], l.split(" ")[2]) for l in body if l.startswith("name ")]
            kept = [int(x) for l in body if l.startswith("keep_slot ") for x in l.split(" ")[1:]]
            free_off = min([o for _, o in named] + [0]) - 64                      # an offset the block does not name
            free_reg = [r for r in mine if r not in [x for _, x in regs] and r not in ("rsp", "sp")][-1]
            twice = lambda name: f"gives the name {name} twice"
            for i, line in enumerate(body):
                word = line.split(" ")[0]
                if word in FRAME_RECORDS:
                    put(body[:i] + body[i + 1:], f"without `{line}`")
                if word == "slot":
                    name, off = line.split(" ")[1], int(line.split(" ")[2])
                    for to in (off + 8, off - 8, off + 4, off + 1, 0, -1024):
                        if to not in [o for _, o in named]:
                            put(body[:i] + [f"slot {name} {to}"] + body[i + 1:], f"`{line}` at {to}")
                    put(body[:i + 1] + [f"slot {name} {free_off}"] + body[i + 1:], f"`{line}` then the name again at {free_off}", twice(name))
                    put(body[:i] + [f"slot {name} {free_off}"] + body[i:], f"the name at {free_off} then `{line}`", twice(name))
                    put(body[:i + 1] + [line] + body[i + 1:], f"`{line}` twice", twice(name))
                    put(body[:i + 1] + [f"slot other_{name} {off}"] + body[i + 1:], f"`{line}` then another name there",
                        f"gives stack slot {off} two names")
                    put(body[:i + 1] + [f"name {name} {free_reg}"] + body[i + 1:], f"`{line}` and a register of that name", twice(name))
                if word == "name":
                    name, reg = line.split(" ")[1], line.split(" ")[2]
                    put(body[:i + 1] + [f"name {name} {free_reg}"] + body[i + 1:], f"`{line}` then the name again for {free_reg}", twice(name))
                    put(body[:i] + [f"name {name} {free_reg}"] + body[i:], f"the name for {free_reg} then `{line}`", twice(name))
                    put(body[:i + 1] + [line] + body[i + 1:], f"`{line}` twice", twice(name))
                    put(body[:i + 1] + [f"name other_{name} {reg}"] + body[i + 1:], f"`{line}` then another name for {reg}",
                        f"gives register {reg} two names")
                    put(body[:i + 1] + [f"slot {name} {free_off}"] + body[i + 1:], f"`{line}` and a slot of that name", twice(name))
                    if reg in mine[:16]:
                        other = theirs[mine.index(reg)]
                        put(body[:i] + [f"name {name} {other}"] + body[i + 1:], f"`{line}` with the other machine's {other}",
                            f"no register {other} on ")
                if word in ("keep", "marked", "marked_result"):
                    toks = line.split(" ")
                    k = next((k for k, tok in enumerate(toks) if k and tok in mine[:16]), None)
                    if k is not None:
                        other = theirs[mine.index(toks[k])]
                        put(body[:i] + [" ".join(toks[:k] + [other] + toks[k + 1:])] + body[i + 1:],
                            f"`{word}` with the other machine's {other} for {toks[k]}", f"no register {other} on ")
                    put(body[:i] + [line + " r99"] + body[i + 1:], f"`{word}` of a register there is none of", "no register r99 on ")
            # a name the statement gives a meaning (its first argument): one verdict, whichever it is
            put(body + [f"name a0 {free_reg}"], f"the name of an argument for {free_reg}")
            if kind != "check":
                for _, off in named:
                    if off not in kept:
                        put(body + [f"keep_slot {off}"], f"keeps {off}")
                    put(body + [f"drop_slot {off}"], f"drops {off}")
                    put(body + [f"marked_frame {off}"], f"marks {off}")
                    put(body + [f"marked_frame_result {off}"], f"marks {off} for the result")
                for off in kept:
                    rest = [k for k in kept if k != off]
                    put([l for l in body if not l.startswith("keep_slot ")] + (["keep_slot " + " ".join(map(str, rest))] if rest else []),
                        f"no longer keeps {off}")
                put(body + ["keep_slot -4096"], "keeps a slot it does not name")
        return out

    def test_05_one_changed_record_gets_one_verdict_and_the_rules_of_the_records_hold(self):
        pairs, apart, wrong = collections.Counter(), [], []
        rules = collections.Counter()               # (target, kind of block, rule) -> changed proofs refused for it by both
        for arch in ARCHES:
            # (what is refused twice in ONE block is as it should be in two: the loop's place and the join)
            self.assertGreaterEqual(self.pack("sum_stack_loop", arch)[1].count("\nslot ode_s_i "), 2)
            for fn in FNS:
                obj, text, _ = self.pack(fn, arch)
                for kind, what, proof, why in self.mutants(text, arch):
                    said = self.audit(obj, proof)
                    pair = (said["odeverify"][0], said["verify2"][0])
                    pairs[pair] += 1
                    if pair[0] != pair[1]:
                        apart.append(f"{fn} ({arch}), {what}: odeverify {pair[0]}, verify2 {pair[1]}: "
                                     f"{said['odeverify'][1][:120]!r} / {said['verify2'][1][:120]!r}")
                    if why is not None:
                        got = [v for v in VERIFIERS if said[v][0] == "refused" and why in said[v][1]]
                        if got == list(VERIFIERS):
                            rules[(arch, kind, why.split(" ")[1] if why.startswith("gives") else "machine")] += 1
                        else:
                            wrong.append(f"{fn} ({arch}), {what}: wanted both to refuse with {why!r}; "
                                         f"{said['odeverify'][1][:110]!r} / {said['verify2'][1][:110]!r}")
        self.assertEqual(apart, [], f"{len(apart)} of {sum(pairs.values())} changed proofs get two verdicts:\n" + "\n".join(apart[:12]))
        self.assertEqual(wrong, [], f"{len(wrong)} changed proofs are not refused for the rule they break:\n" + "\n".join(wrong[:12]))
        # Not a test of nothing: many of the changed proofs are refused, some are still shown, and each
        # rule was broken, and refused for it, in each kind of block on each target.
        self.assertGreaterEqual(pairs[("refused", "refused")], 400, pairs)
        self.assertGreaterEqual(pairs[("shown", "shown")], 20, pairs)
        for arch in ARCHES:
            for kind in ("place", "join", "check"):
                for rule in ("the", "register", "stack", "machine"):      # the name twice; a register, a stack slot two names
                    self.assertGreaterEqual(rules[(arch, kind, rule)], 1, f"no changed proof broke {rule!r} in a {kind} on {arch}: {dict(rules)}")

    @unittest.skipUnless(IS_LINUX_X86 and (shutil.which("cc") or shutil.which("gcc")), "runs the x86-64 code on Linux x86-64")
    def test_06_native_results_match_values_computed_here(self):
        objs, syms = {}, {}
        for fn in ("sum_stack_loop", "ct_stack_loop", "join_load", "join_two", "sv_writes"):
            obj = os.path.join(self.td, f"{fn}_native.o")
            res = ode_audit.pack_verified(self.src, None, obj, os.path.join(self.td, f"{fn}_native.proof"),
                                          fn_name=fn, target="x86_64", c_abi=True, verifier="both")
            self.assertEqual(res["verdict"], "shown", fn)
            objs[fn], syms[fn] = obj, res["symbol"]
        rng = random.Random(20261129)
        checks = []
        for n in (0, 1, 2, 3, 999, 1000):                      # the bounds of `requires n <= 1000`, and next to them
            checks.append(f"CHK({syms['sum_stack_loop']}({n}ULL) == {n * (n + 1) // 2}ULL);")
        arrays = []
        for k, (n, fill) in enumerate([(0, None), (1, 0), (1, 255), (2, 255), (255, 255), (256, 255), (256, 0), (256, None), (97, None)]):
            data = [rng.randrange(256) if fill is None else fill for _ in range(n)]
            arrays.append(f"static const uint8_t a{k}[{max(n, 1)}] = {{{', '.join(map(str, data)) or '0'}}};")
            checks.append(f"CHK({syms['ct_stack_loop']}(a{k}, {n}ULL) == {sum(data)}ULL);")
        for k, b0 in enumerate((0, 1, 2, 255)):
            arrays.append(f"static const uint8_t b{k}[4] = {{{b0}, 9, 9, 9}};")
            for x in (0, 1, 2, 99, 100):
                checks.append(f"CHK({syms['join_load']}(b{k}, 4ULL, {x}ULL) == {x}ULL);")
        for x in (0, 1, 2, 99, 100):
            checks.append(f"CHK({syms['join_two']}({x}ULL) == {x}ULL);")
        for k, src in enumerate([[0] * 64, [255] * 64, [rng.randrange(256) for _ in range(64)]]):
            want = [(v + 1) % 256 for v in src]
            arrays.append(f"static const uint8_t s{k}[64] = {{{', '.join(map(str, src))}}};")
            arrays.append(f"static const uint8_t w{k}[64] = {{{', '.join(map(str, want))}}};")
            checks.append(f"memset(out, 0xA5, sizeof out); CHK({syms['sv_writes']}(out + 8, s{k}, 64ULL) == 1ULL);")
            checks.append(f"CHK(memcmp(out + 8, w{k}, 64) == 0);")
            checks.append("for (int i = 0; i < 8; i++) { CHK(out[i] == 0xA5); CHK(out[72 + i] == 0xA5); }")    # nothing beside the 64 bytes
        c_src = "\n".join([
            "#include <stdint.h>", "#include <stdio.h>", "#include <string.h>",
            f"uint64_t {syms['sum_stack_loop']}(uint64_t);",
            f"uint64_t {syms['ct_stack_loop']}(const uint8_t *, uint64_t);",
            f"uint64_t {syms['join_load']}(const uint8_t *, uint64_t, uint64_t);",
            f"uint64_t {syms['join_two']}(uint64_t);",
            f"uint64_t {syms['sv_writes']}(uint8_t *, const uint8_t *, uint64_t);",
            '#define CHK(c) do { if (!(c)) { fprintf(stderr, "FAIL line %d\\n", __LINE__); return 1; } } while (0)',
            *arrays,
            "int main(void) {", "    uint8_t out[80];", *("    " + c for c in checks),
            f'    printf("frame_vars_native: OK %d\\n", {len(checks)});', "    return 0;", "}", ""])
        c_path, exe = os.path.join(self.td, "run_native.c"), os.path.join(self.td, "run_native")
        with open(c_path, "w") as f:
            f.write(c_src)
        subprocess.run([shutil.which("cc") or shutil.which("gcc"), "-O1", "-o", exe, c_path, *objs.values()], check=True, capture_output=True, text=True)
        r = subprocess.run([exe], capture_output=True, text=True)
        self.assertEqual((r.returncode, r.stdout.strip()), (0, f"frame_vars_native: OK {len(checks)}"), r.stderr)


if __name__ == "__main__":
    unittest.main()
