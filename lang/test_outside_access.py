"""Code that reads or writes outside its arguments and its frame is refused with that access.

Before a proof is looked for, the code is run on sixteen inputs. A run was judged only by what it left
behind: the result, the bytes written, the registers to be kept. Memory that is no argument reads as
zero in such a run, so code that read past the end of an argument went on, computed something else, and
was told "all 32 words differ". In the last suite 13 of the 32 refusals with a counterexample (three
models) were of code that read or wrote outside its arguments: a loop that went on past the 64 round
constants, an offset past the end of the message blocks, 16-byte stores laid 4 bytes apart into a buffer
of the stack. None was told so. Code that read outside and whose result did not depend on it was not
refused by the run at all.

Now the first thing a run is judged by is each read and write: it must be inside one argument, or in the
frame in use (from the stack pointer up to where it was when the function was entered; on x86-64 the
return address is above that). The first that is not is the counterexample, with its line and statement,
the argument it is nearest and how far from its start, and the argument's length. The arguments of a run
are laid a mebibyte apart, so that an access just outside one is near no other. The tables have no
instruction that reads memory but through a register (the three `[rip + DATA]` rows are constants), and
a prefetch reads nothing. What is tested, on x86-64 and AArch64:

- test_01: a read past the end of an argument, half inside it, and before its start; a write past the
  end and half inside: each refused with a proof that says which, in an instruction block and in the
  high-level language; with the last byte inside, the code is `shown`;
- test_02: the frame: a read or write above it (the return address, the caller's), half above it, and
  below the stack pointer are refused; within it they are not, and the code is `shown`;
- test_03: the access is what is said, not what came of it: for code whose result is wrong as well, and
  for code whose result does not depend on what it read (which the run did not refuse at all);
- test_04: 16-byte stores 4 bytes apart into a buffer of the stack: the first that runs past it is named;
- test_05: a prefetch past the end of an argument is no access;
- test_06: an access of a function that is called is refused as its caller's, with the called line;
- test_07: an address that is near no argument and not on the stack is given as it is; without the
  source's lines the function and the offset of the instruction are given;
- test_08: the run refuses an access exactly where the verifiers do: random lengths, sizes and offsets,
  each asked of both verifiers with the run turned off;
- test_09: the lane trace of code that reads past an argument has no word of the next argument.
"""
import os
import random
import re
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck"), os.path.join(ROOT, "advice")):
    if d not in sys.path:
        sys.path.insert(0, d)

import estimate
import ode_audit
import ode_tool
import ode_unified
import refute_conc

ARCHES = ("x86_64", "arm64")
VERIFIERS = ("odeverify", "verify2")
REFUSED = "refused with a proof: concrete execution disagrees with contract (%s)"
HEAD = {"x86_64": "for x86_64 needs avx {", "arm64": "for arm64 {"}
ZERO = {"x86_64": "mov rax, 0", "arm64": "mov x0, 0"}
# a read of 8 and of 16 bytes at OFF from the start of the first argument
READ = {8: {"x86_64": "mov rax, [rdi + OFF]", "arm64": "ldr x2, [x0, OFF]"},
        16: {"x86_64": "vmovdqu xmm0, [rdi + OFF]", "arm64": "ldr q0, [x0, OFF]"}}
# the first 8 or 16 bytes of the second argument into a register, and that register written at OFF of the first
TAKE = {8: {"x86_64": "mov rax, [rsi]", "arm64": "ldr x2, [x1, 0]"}, 16: {"x86_64": "vmovdqu xmm0, [rsi]", "arm64": "ldr q0, [x1, 0]"}}
PUT = {8: {"x86_64": "mov [rdi + OFF], rax", "arm64": "str x2, [x0, OFF]"}, 16: {"x86_64": "vmovdqu [rdi + OFF], xmm0", "arm64": "str q0, [x0, OFF]"}}


def reading(arch, length, body, stack=0):
    """A function of instructions `body` on `a` of `length` bytes that returns 0 whatever it reads."""
    return (f"fn f(a: {length} bytes, v: u64) -> u64\n    requires v <= 9\n    returns 0\n    trace depends on nothing\n    stack {stack}\n"
            f"{HEAD[arch]}\n" + "".join(f"    {insn}\n" for insn in body) + f"    {ZERO[arch]}\n    ret\n}}\n")


def writing(arch, size, times, last):
    """A function that writes the `size` bytes of `a` to `out`, `times` times over, one after the
    other: `out` is just that long. Then it writes them once more, at `last`."""
    words = ", ".join(f"w[{i}]" for i in range(size // 4))
    body = [TAKE[size][arch]] + [PUT[size][arch].replace("OFF", str(k * size)) for k in range(times)] + [PUT[size][arch].replace("OFF", str(last))]
    return (f"def over(w) {{ [{', '.join([words] * times)}] }}\n"
            f"fn f(out: {size * times} bytes, a: {size} bytes)\n    requires disjoint(out, a, 1)\n    ensures out = bytes_of(over(words(a)))\n"
            f"    trace depends on nothing\n    stack 0\n{HEAD[arch]}\n" + "".join(f"    {insn}\n" for insn in body) + "    ret\n}\n")


def line_of(src, statement, nth=-1):
    """The line of a statement of a source (the last of that text, or the `nth`)."""
    return [i + 1 for i, l in enumerate(src.splitlines()) if l.strip() == statement][nth]


def said(line, text, verb, size, where):
    return f"line {line} (`{text}`) {verb} {size} byte{'' if size == 1 else 's'} {where}"


def outside(name, off, length):
    return f"at `{name}` {'-' if off < 0 else '+'} {abs(off)}, which is not inside `{name}` ({length} bytes)"


class OutsideAccessTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.td = tempfile.mkdtemp(prefix="ode_outside_")
        cls.n = 0

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.td, ignore_errors=True)

    def path(self, src_text):
        type(self).n += 1
        p = os.path.join(self.td, f"t{self.n}.ode")
        with open(p, "w") as f:
            f.write(src_text)
        return p

    def pack(self, src_text, arch, run=True):
        """Pack `f`: ("shown", None), or (the reason of the refusal, its note). `run=False`: the
        verifiers alone are asked, the code is not run first."""
        p = self.path(src_text)
        old = os.environ.get("ODE_PREFILTER")
        os.environ["ODE_PREFILTER"] = "1" if run else "0"
        try:
            res = ode_audit.pack_verified(p, None, p + ".o", p + ".proof", fn_name="f", target=arch, c_abi=True, verifier="both")
        except ode_audit.PackProofError as e:
            return " / ".join(l.strip() for l in str(e.reason).splitlines()), str(e.extra_note or "")
        finally:
            if old is None:
                del os.environ["ODE_PREFILTER"]
            else:
                os.environ["ODE_PREFILTER"] = old
        for v in VERIFIERS:
            self.assertTrue(res["verifiers"][v]["ok"], (arch, v))
        return res["verdict"], None

    def refused(self, src_text, arch, what, probe=1):
        """The code is refused by the run, for `what`, on probe `probe`; and the verifiers, asked alone,
        do not show it either."""
        reason, note = self.pack(src_text, arch)
        self.assertEqual(reason, REFUSED % what)
        lines = note.splitlines()
        self.assertEqual(lines[0], f"counterexample (f, FALSE on probe #{probe}):")
        self.assertEqual(lines[1], f"  why:      {what}")
        self.assertEqual(lines[3], "  expected: every read and write inside one argument or the frame in use")
        alone, _ = self.pack(src_text, arch, run=False)
        self.assertNotEqual(alone, "shown")
        self.assertFalse(alone.startswith("refused with a proof"), alone)
        return note

    def test_01_an_access_outside_an_argument_is_refused_and_said(self):
        for arch in ARCHES:
            for size in (8, 16):
                text = READ[size][arch]
                self.assertEqual(self.pack(reading(arch, 32, [text.replace("OFF", str(32 - size))]), arch), ("shown", None), (arch, size))
                # x86-64 takes any offset; of AArch64's instructions the table has those whose offset is a multiple of the size
                for off in (32, 32 - size // 2) if arch == "x86_64" else (32,):
                    with self.subTest(arch=arch, reads=size, off=off):
                        insn = text.replace("OFF", str(off))
                        self.refused(reading(arch, 32, [insn]), arch, said(7, insn, "reads", size, outside("a", off, 32)))
                self.assertEqual(self.pack(writing(arch, size, 2, size), arch), ("shown", None), (arch, size))
                for last in (2 * size, 2 * size - size // 2) if arch == "x86_64" else (2 * size,):
                    with self.subTest(arch=arch, writes=size, last=last):
                        src = writing(arch, size, 2, last)
                        insn = PUT[size][arch].replace("OFF", str(last))
                        self.refused(src, arch, said(line_of(src, insn), insn, "writes", size, outside("out", last, 2 * size)))
            if arch == "x86_64":  # before the start
                self.refused(reading(arch, 32, ["mov rax, [rdi - 8]"]), arch, said(7, "mov rax, [rdi - 8]", "reads", 8, outside("a", -8, 32)))
        # in the high-level language the statement is given
        hl = """\
def same(w) { w[0..4] }
fn f(out: 16 bytes, a: 32 bytes)
    requires disjoint(out, a, 1)
    ensures out = bytes_of(same(words(a)))
{
    let x: u32x4 := a.u32x4(0)
    let y: u32x4 := a.u32x4(16)
    out.u32x4(0) := x
}
"""
        for arch in ARCHES:
            self.assertEqual(self.pack(hl, arch), ("shown", None))
            self.refused(hl.replace("a.u32x4(16)", "a.u32x4(24)"), arch, said(7, "let y: u32x4 := a.u32x4(24)", "reads", 16, outside("a", 24, 32)))
            wrote = hl.replace("out.u32x4(0) := x", "out.u32x4(0) := x\n    out.u32x4(4) := x")
            self.refused(wrote, arch, said(9, "out.u32x4(4) := x", "writes", 16, outside("out", 4, 16)))
            one_byte = hl.replace("let y: u32x4 := a.u32x4(16)", "let b: u64 := a[32]")
            self.refused(one_byte, arch, said(7, "let b: u64 := a[32]", "reads", 1, outside("a", 32, 32)))

    def test_02_the_frame_in_use(self):
        frame = {
            "x86_64": (
                (["mov rax, [rsp]"], 0, "reads", "8 of them above the frame in use"),                       # the return address
                (["mov rax, [rsp + 8]"], 0, "reads", "8 of them above the frame in use"),                   # the caller's
                (["mov [rsp], rdi"], 0, "writes", "8 of them above the frame in use"),
                (["mov [rsp - 8], rdi"], 8, "writes", "8 of them below the stack pointer"),
                (["sub rsp, 16", "mov [rsp + 16], rdi", "add rsp, 16"], 16, "writes", "8 of them above the frame in use"),
                (["sub rsp, 16", "mov [rsp + 12], rdi", "add rsp, 16"], 16, "writes", "4 of them above the frame in use"),
                (["sub rsp, 16", "mov [rsp - 4], rdi", "add rsp, 16"], 16, "writes", "4 of them below the stack pointer"),
                # 16 bytes about a frame of 8: 4 below it, 8 in it, 4 above it
                (["sub rsp, 8", "vmovdqu [rsp - 4], xmm0", "add rsp, 8"], 8, "writes", "4 of them below the stack pointer and 4 of them above the frame in use"),
            ),
            "arm64": (
                (["ldr x2, [sp, 0]"], 0, "reads", "8 of them above the frame in use"),
                (["sub sp, sp, 16", "str x0, [sp, 16]", "add sp, sp, 16"], 16, "writes", "8 of them above the frame in use"),
            ),
        }
        within = {
            # `push` writes where the stack pointer comes to be, `pop` reads where it was
            "x86_64": (["sub rsp, 16", "mov [rsp], rdi", "add rsp, 16"], ["sub rsp, 16", "mov [rsp + 8], rdi", "mov rax, [rsp + 8]", "add rsp, 16"],
                       ["push rbx", "pop rbx"]),
            "arm64": (["sub sp, sp, 16", "str x0, [sp, 0]", "add sp, sp, 16"], ["sub sp, sp, 16", "str x0, [sp, 8]", "ldr x2, [sp, 8]", "add sp, sp, 16"]),
        }
        for arch in ARCHES:
            for body, stack, verb, where in frame[arch]:
                with self.subTest(arch=arch, body=body):
                    src = reading(arch, 32, body, stack=stack)
                    insn = [i for i in body if "[" in i][0]
                    self.refused(src, arch, said(line_of(src, insn), insn, verb, 16 if "xmm" in insn else 8, "on the stack, " + where))
            for body in within[arch]:
                self.assertEqual(self.pack(reading(arch, 32, body, stack=16), arch), ("shown", None), (arch, body))
            # deeper than the contract's `stack`, with every access in the frame in use: the run has
            # nothing to say of it, the verifiers do
            reason, _ = self.pack(reading(arch, 32, within[arch][0], stack=8), arch)
            self.assertTrue(reason.startswith("need entail"), reason)

    def test_03_the_access_is_what_is_said_and_not_what_came_of_it(self):
        src = """\
fn f(a: 16 bytes) -> u64
    returns 0
    trace depends on nothing
{
    let x: u64 := a.u64(0)
    let y: u64 := a.u64(OFF)
    return RESULT
}
"""
        for arch in ARCHES:
            what = said(6, "let y: u64 := a.u64(12)", "reads", 8, outside("a", 12, 16))
            # a result that does not depend on what was read, and one that is wrong whatever was read
            self.refused(src.replace("OFF", "12").replace("RESULT", "0"), arch, what)
            self.refused(src.replace("OFF", "12").replace("RESULT", "1"), arch, what)
            # with the read inside, the first is shown and the second is refused for its result
            self.assertEqual(self.pack(src.replace("OFF", "8").replace("RESULT", "0"), arch), ("shown", None))
            reason, _ = self.pack(src.replace("OFF", "8").replace("RESULT", "1"), arch)
            self.assertEqual(reason, REFUSED % f"return value in {'rax' if arch == 'x86_64' else 'x0'} disagrees with contract")

    def test_04_stores_laid_closer_than_they_are_long_run_past_a_buffer_of_the_stack(self):
        src = """\
def same(w) { w }
fn f(out: 16 bytes, a: 16 bytes)
    requires disjoint(out, a, 1)
    ensures out = bytes_of(same(words(a)))
{
    buf s[32] align 16
    let x: u32x4 := a.u32x4(0)
    for t in 0..8 unroll {
        s.u32x4(t * 4) := x
    }
    out.u32x4(0) := s.u32x4(0)
}
"""
        for arch in ARCHES:
            # the stores at 0, 4, 8, 12 and 16 are inside the 32 bytes, the one at 20 is the first that
            # is not: its last 4 bytes are past the buffer, which is the top of the frame
            self.refused(src, arch, said(9, "s.u32x4(t * 4) := x", "writes", 16, "on the stack, 4 of them above the frame in use"))
            # 16 bytes apart the two that the buffer holds are inside it, and the code is shown
            self.assertEqual(self.pack(src.replace("0..8", "0..2").replace("t * 4", "t * 16"), arch), ("shown", None))

    def test_05_a_prefetch_is_no_access(self):
        far = {"x86_64": "prefetcht0 byte ptr [rdi + 4096]", "arm64": "prfm pldl1keep, [x0, 4096]"}
        for arch in ARCHES:
            self.assertEqual(self.pack(reading(arch, 32, [far[arch]]), arch), ("shown", None), arch)

    def test_06_an_access_of_a_called_function_is_its_caller_s(self):
        src = """\
def same(w) { w }
fn h(out: 16 bytes, q: 16 bytes)
    requires disjoint(out, q, 1)
    ensures out = bytes_of(same(words(q)))
{
    out.u32x4(0) := q.u32x4(0)
}
fn f(out: 16 bytes, p: 16 bytes)
    requires disjoint(out, p, 1)
    ensures out = bytes_of(same(words(p)))
{
    h(out, p)
}
"""
        for arch in ARCHES:
            self.assertEqual(self.pack(src, arch), ("shown", None))
            # the line is the called function's; the argument is named as the function that was packed has it
            self.refused(src.replace("q.u32x4(0)", "q.u32x4(4)"), arch, said(6, "out.u32x4(0) := q.u32x4(4)", "reads", 16, outside("p", 4, 16)))

    def built(self, src_text, arch):
        """The decoded programs, the contract's text and the line maps of a source, as `ode advise` makes them."""
        p = self.path(src_text)
        target, compiled = ode_tool.compile_source(p, None, target=arch)
        with open(p, encoding="utf-8") as f:
            parsed = ode_unified.parse_unified(f.read(), p)
        spec_text, _ = ode_unified.extract_spec(parsed, target_key=target, fn_name="f", include_calling=True, src=p)
        progs, lmaps = {}, {}
        for info in compiled:
            op = os.path.join(self.td, f"{info['symbol']}_{self.n}.o")
            with open(op, "wb") as f:
                f.write(info["elf"])
            _, progs[info["symbol"]] = estimate.decode_object(op, info["symbol"], target)
            lmaps[info["symbol"]] = info["line_map"]
        return progs, spec_text, lmaps

    def test_07_an_address_near_nothing_and_a_run_without_the_source_s_lines(self):
        # the second argument is a number: what is read through it is near no argument (it is 0 on the first probe)
        through = {"x86_64": "mov rax, [rsi]", "arm64": "ldr x2, [x1, 0]"}
        for arch in ARCHES:
            self.refused(reading(arch, 32, [through[arch]]), arch,
                         said(7, through[arch], "reads", 8, "at address 0x0, which is in no argument and not on the stack"))
            insn = READ[8][arch].replace("OFF", "32")
            progs, spec_text, lmaps = self.built(reading(arch, 32, [insn]), arch)
            with_lines = refute_conc.refute_function(progs, "f", spec_text, arch, line_maps=lmaps)
            without = refute_conc.refute_function(progs, "f", spec_text, arch)
            self.assertEqual(with_lines["reason"], said(7, insn, "reads", 8, outside("a", 32, 32)))
            self.assertEqual(without["reason"], f"`f`+0x0 reads 8 bytes {outside('a', 32, 32)}")
            self.assertEqual({k: v for k, v in with_lines.items() if k != "reason"}, {k: v for k, v in without.items() if k != "reason"})
            self.assertEqual((without["status"], without["cases_run"], without["actual"]), ("FALSE", 1, "8 bytes read at `a` + 32"))

    def test_08_the_run_refuses_an_access_exactly_where_the_verifiers_do(self):
        seeds = int(os.environ.get("ODE_OUTSIDE_SEEDS", "24"))
        for arch in ARCHES:
            rng = random.Random(77 + len(arch))
            inside = 0
            for _ in range(seeds):
                size = rng.choice((8, 16))
                if rng.random() < 0.5:
                    length = rng.randrange(size, 80)
                    off = max(0, (length - size) // size * size + size * rng.randrange(-2, 3))  # about the end, in steps of the size
                    insn = READ[size][arch].replace("OFF", str(off))
                    src, ok, verb, name = reading(arch, length, [insn]), off + size <= length, "reads", "a"
                else:
                    times = rng.randrange(1, 4)
                    length, off = size * times, size * (times + rng.randrange(-1, 2))
                    insn = PUT[size][arch].replace("OFF", str(off))
                    src, ok, verb, name = writing(arch, size, times, off), off + size <= length, "writes", "out"
                alone, _ = self.pack(src, arch, run=False)
                with_run, _ = self.pack(src, arch)
                if ok:
                    inside += 1
                    self.assertEqual((alone, with_run), ("shown", "shown"), (arch, insn, length))
                else:
                    self.assertNotEqual(alone, "shown", (arch, insn, length))
                    self.assertFalse(alone.startswith("refused with a proof"), alone)
                    self.assertEqual(with_run, REFUSED % said(line_of(src, insn), insn, verb, size, outside(name, off, length)), (arch, insn, length))
            self.assertGreaterEqual(min(inside, seeds - inside), 3, "the offsets drawn are of both kinds")

    def test_09_the_lane_trace_has_no_word_of_the_next_argument(self):
        src = """\
def same(w) { w[0..4] }
fn f(out: 16 bytes, a: 64 bytes, b: 64 bytes)
    requires disjoint(out, a, b, 1)
    ensures out = bytes_of(same(words(a)))
{
    out.u32x4(0) := a.u32x4(56)
}
"""
        for arch in ARCHES:
            note = self.refused(src, arch, said(6, "out.u32x4(0) := a.u32x4(56)", "reads", 16, outside("a", 56, 64)))
            trace = [l for l in note.splitlines() if l.startswith("  line ")]
            self.assertEqual(len(trace), 1)
            self.assertTrue(trace[0].endswith("= [a[14], a[15], 0x00000000, 0x00000000]"), trace[0])
            # `ode advise --lanes` says the same of it
            said_by_advise = ode_tool.run_advise(self.path(src), fn_name="f", target=arch, show_lanes=True)["lanes_text"].splitlines()
            self.assertEqual(sorted(said_by_advise), sorted(note.splitlines()))
            # just past `a`: were the arguments laid one after the other, these would be the first 16 bytes of `b`
            self.refused(src.replace("a.u32x4(56)", "a.u32x4(64)"), arch, said(6, "out.u32x4(0) := a.u32x4(64)", "reads", 16, outside("a", 64, 64)))


if __name__ == "__main__":
    unittest.main()
