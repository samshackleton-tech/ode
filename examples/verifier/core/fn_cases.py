"""Pairs of objects: one that does not keep its contract, and its twin, which does and differs in that alone.

`./accord-verify-ode` has to refuse the first and show the second. The version published on December 23, 2026 called the first of
many of these pairs `shown`. `test_fn_verify.py` runs each too: the first returns something else than its contract says,
never returns, or changes what it has to keep, uses or shows more than its contract allows; the second does as it says.
"""
from dataclasses import dataclass

from fn_emulate import KEPT, REGISTERS
from fn_objects import JUMPS, assemble, contract, link, name_of, proof, write_object


@dataclass
class Fn:
    """One function: its object, and what its contract says it returns for `args`."""
    arch: str
    code: bytes
    acc: bytes
    says: int
    args: tuple = ()
    prf: bytes = proof()
    relocs: tuple = ()
    alice: "Fn" = None                        # the function it calls
    file: bytes = b""                         # the object, if it was made elsewhere

    @property
    def obj(self):
        return write_object(self.arch, self.code, self.acc, self.prf, self.called or None, self.relocs)

    @property
    def called(self):
        return self.alice.acc if self.alice else b""

    @property
    def want(self):
        return name_of(self.acc)

    @property
    def linked(self):
        return link(self.obj, self.alice and self.alice.obj)


@dataclass
class Case:
    tag: str
    what: str
    bad: Fn
    good: Fn
    seen: bool = True                         # what is wrong with `bad` shows when it is run

    @property
    def arch(self):
        return self.bad.arch


X, A = "x86_64", "arm64"


def number(arch, says, *lines, value=None, stack=0, **more):
    """A function that is to return the number `says`; the contract writes it as `value`."""
    return Fn(arch, assemble(arch, *lines), contract("f0()", value=says if value is None else value, stack=stack), says, **more)


def size(arch, lines):
    """How many bytes these lines are."""
    return sum(0 if line.endswith(":") else 2 + 2 * (arch == A) if line.split(" ")[0] in JUMPS[arch] else len(assemble(arch, line)) for line in lines)


def calls_in(arch, lines):
    """Where the calls among these lines have to be set."""
    return [size(arch, lines[:k]) + (arch == X) for k, line in enumerate(lines) if line in ("call", "bl")]


def calling(arch, says, alice, *lines, stack=64, relocs=None):
    """A function that calls `alice`. `relocs`: which of its calls go there; None: all."""
    return number(arch, says, *lines, stack=stack, relocs=calls_in(arch, lines) if relocs is None else relocs, alice=alice)


def of(arch, says, params, args, *lines, result=None, stack=0, ret="vartime u64"):
    """A function with parameters, which returns `says` for `args`: a number, or the parameter `result`."""
    acc = contract(result or "f0()", params, ret=ret, value=None if result else says, stack=stack)
    return Fn(arch, assemble(arch, *lines), acc, says, args)


def loop(arch, place, names, *facts, less, keeps=None):
    """The proof for a loop: where it starts, its variables, what is true at the start of every round, and the difference that
    gets less. It keeps every register but the variables, or those that `keeps` says."""
    if keeps is None: keeps = [r for r in REGISTERS[arch] if r not in (*names, "x18")]
    return proof(f"place {place}", *(f"name {n} {n}" for n in names), *(f"fact (bin {fact})" for fact in facts), "keep " + " ".join(keeps), f"decreases (bin - {less})")


# --- Numbers ---

def numbers():
    yield Case("B", "changes r12, which a caller relies on",
               number(X, 8, "mov rax, 8", "mov r12, 1", "ret"), number(X, 8, "mov rax, 8", "mov r11, 1", "ret"))
    for k in range(19, 30):
        yield Case("B", f"changes x{k}, which a caller relies on", number(A, 8, "mov x0, 8", f"mov x{k}, 1", "ret"), number(A, 8, "mov x0, 8", f"mov x{k % 9 + 9}, 1", "ret"))
    yield Case("CC", "keeps a number in x18, which is the platform's", number(A, 8, "=120180D2", "=E00312AA", "ret"), number(A, 8, "=110180D2", "=E00311AA", "ret"), seen=False)
    yield Case("D", "adds past 2^32, which arithmetic modulo 2^32 takes for 6",
               number(X, 6, "mov rax, 2147483647", "add rax, rax", "add rax, 8", "ret"),
               number(X, 4294967295, "mov rax, 2147483647", "add rax, rax", "add rax, 1", "ret"))
    yield Case("D", "doubles 65535 seventeen times, past 2^32",
               number(A, (65535 << 17) % 2**32, "mov x0, 65535", *["add x0, x0, x0"] * 17, "ret"),
               number(A, 65535 << 16, "mov x0, 65535", *["add x0, x0, x0"] * 16, "ret"))
    yield Case("E", "`mov rax, imm32` extends the sign",
               number(X, 4294967295, "=48C7C0FFFFFFFF", "ret"), number(X, 2147483647, "=48C7C0FFFFFF7F", "ret"))
    yield Case("E2", "`add rax, imm8` extends the sign",
               number(X, 208, "mov rax, 8", "=4883C0C8", "ret"), number(X, 208, "mov rax, 8", "=4881C0C8000000", "ret"))
    yield Case("F", "uses r11, which was never set and is not 0",
               number(X, 0, "mov rax, 8", "and rax, r11", "ret"), number(X, 0, "mov rax, 8", "mov r11, 0", "and rax, r11", "ret"))
    yield Case("F", "uses x9, which was never set and is not 0",
               number(A, 0, "mov x0, 8", "and x0, x0, x9", "ret"), number(A, 0, "mov x0, 8", "mov x9, 0", "and x0, x0, x9", "ret"))
    yield Case("Z", "returns the contract's number modulo 2^32",
               number(X, 2**32 + 8, "mov rax, 8", "ret"), number(X, 8, "mov rax, 8", "ret"))
    yield Case("AA", "returns the contract's sum modulo 2^64",
               number(X, 2**64 + 8, "mov rax, 8", "ret", value="18446744073709551615 + 9"), number(X, 8, "mov rax, 8", "ret", value="4 + 9 - 5"))
    acc = contract("f0() + 1", value=8)
    yield Case("J", "returns f0(), where the contract says f0() + 1",
               Fn(X, assemble(X, "mov rax, 8", "ret"), acc, 9), Fn(X, assemble(X, "mov rax, 9", "ret"), acc, 9))
    yield Case("BA", "a move of 32 bits, which loses the rest", number(X, 0, "mov rax, 0", "sub rax, 1", "=89C0", "add rax, 1", "ret"),
               number(X, 0, "mov rax, 0", "add rax, 1", "sub rax, 1", "ret"))
    yield Case("AC", "exchanges r8 and rax: a `nop` with a prefix", number(X, 8, "mov rax, 8", "=4990", "ret"), number(X, 8, "mov rax, 8", "=90", "ret"))
    yield Case("O", "an `add` between the comparison and the move that depends on it",
               number(X, 10, "mov rax, 8", "mov rcx, 10", "cmp rax, 100", "add rcx, 0", "cmovb rax, rcx", "ret"),
               number(X, 10, "mov rax, 8", "mov rcx, 10", "cmp rax, 100", "cmovb rax, rcx", "ret"))
    for arch, choose in ((X, ("mov rcx, 5", "mov rax, 7", "mov rdx, 42", "cmp rcx, {}", "cmove rax, rdx", "ret")), (A, ("mov x1, 5", "mov x0, 7", "mov x2, 42", "cmp x1, {}", "csel x0, x2, x0, eq", "ret"))):
        yield Case("CG", "a move if two are equal, which are not", *(number(arch, 42, *(line.format(n) for line in choose)) for n in (6, 5)))
    yield Case("AX", "a move on a condition, taken for one on another",
               number(X, 5, "mov r8, 5", "mov rcx, 7", "mov rdx, 9", "cmp r8, 5", "cmovne rcx, r8", "mov rax, rcx", "ret"),
               number(X, 7, "mov r8, 5", "mov rcx, 7", "mov rdx, 9", "cmp r8, 5", "cmovne rcx, r8", "mov rax, rcx", "ret"))
    yield Case("AD", "a selection from three registers",
               number(A, 9, "mov x0, 9", "mov x1, 5", "mov x2, 7", "cmp x1, 100", "csel x0, x1, x2, hi", "ret"),
               number(A, 7, "mov x0, 9", "mov x1, 5", "mov x2, 7", "cmp x1, 100", "csel x0, x1, x2, hi", "ret"))
    for arch, start, ways in ((X, ("mov rax, 12", "mov rcx, 10"), {"and": "and rax, rcx", "or": "or rax, rcx", "exclusive or": "xor rax, rcx"}),
                              (A, ("mov x0, 12", "mov x1, 10"), {"and": "and x0, x0, x1", "or": "orr x0, x0, x1", "exclusive or": "eor x0, x0, x1"})):
        for says, its, other in ((8, "and", "or"), (14, "or", "exclusive or"), (6, "exclusive or", "and")):
            yield Case("BH", f"12 `{other}` 10, for 12 `{its}` 10", number(arch, says, *start, ways[other], "ret"), number(arch, says, *start, ways[its], "ret"))
    given = lambda *lines: of(X, 15, "a0: u64 in 10..20", (15,), *lines, "ret", result="a0", ret="u64")
    yield Case("BY", "a number less a parameter, taken for their sum", given("mov rax, 100", "sub rax, rdi", "sub rax, 100"), given("mov rax, 100", "add rax, rdi", "sub rax, 100"))
    yield Case("BY", "the sum of a number and a parameter, taken for a difference", given("mov rax, 5", "add rax, rdi", "add rax, 5"), given("mov rax, 5", "add rax, rdi", "sub rax, 5"))
    for op, how in (("sub", "less"), ("xor", "exclusive or")):
        for says, what in ((8, "what it was"), (1, "1")):
            yield Case("CB", f"a register {how} itself, taken for {what}", number(X, says, "mov rax, 8", f"{op} rax, rax", "ret"), number(X, says, "mov rax, 8", f"{op} rcx, rcx", f"mov rax, {says}", "ret"))
    half = ("mov rcx, 1", *["add rcx, rcx"] * 39)                     # 2^39; no number from 2^40 on is kept
    yield Case("BZ", "2^41, taken modulo 2^41 for 0", number(X, 0, *half, "mov rax, rcx", "add rax, rcx", "add rax, rcx", "add rax, rcx", "ret"),
               number(X, 0, *half, "mov rax, rcx", "sub rax, rcx", "add rax, rcx", "sub rax, rcx", "ret"))
    large = lambda *lines: of(X, 2**39, "a0: vartime u64", (2**39,), *half, "mov rax, rdi", "cmp rdi, rcx", "jb out", *lines, "out:", "ret", result="a0", ret="u64")
    yield Case("BZ", "2^41 less than a parameter, taken for it", large("sub rax, rcx", "mov rdx, rcx", "add rdx, 1", "sub rax, rdx", "mov rsi, rcx", "sub rsi, 1", "add rsi, rcx", "sub rax, rsi"),
               large("sub rax, rcx", "mov rsi, rcx", "sub rsi, 1", "add rsi, 1", "add rax, rsi"))


# --- The stack and other memory ---

def memory():
    yield Case("G", "returns with a register still on the stack",
               number(X, 8, "mov rax, 8", "push rax", "ret", stack=8), number(X, 8, "mov rax, 8", "push rax", "pop rcx", "ret", stack=8))
    yield Case("G", "returns with the stack pointer moved",
               number(A, 8, "mov x0, 8", "sub sp, sp, 16", "ret", stack=16), number(A, 8, "mov x0, 8", "sub sp, sp, 16", "add sp, sp, 16", "ret", stack=16))
    above = lambda do, n: number(A, 8, "mov x0, 8", "mov x9, 3", "sub sp, sp, 16", f"{do} x9, [sp, {n}]", "add sp, sp, 16", "ret", stack=16)
    yield Case("CI", "stores one slot above its own stack", above("str", 16), above("str", 8), seen=False)
    yield Case("CI", "loads from one slot above its own stack", above("ldr", 16), above("ldr", 8), seen=False)
    yield Case("I", "stores and loads through x9 = 0", number(A, 8, "mov x0, 8", "mov x9, 0", "str x0, [x9, 8]", "ldr x0, [x9, 8]", "ret"),
               number(A, 8, "mov x0, 8", "sub sp, sp, 16", "str x0, [sp, 8]", "ldr x0, [sp, 8]", "add sp, sp, 16", "ret", stack=16))
    yield Case("K", "loses the stack pointer", number(X, 8, "mov rax, 8", "=48C7C400000000", "ret"), number(X, 8, "mov rax, 8", "=48C7C100000000", "ret"))
    yield Case("AB", "stores where the caller's rdi points", number(X, 8, "mov rax, 8", "=488907", "ret"), number(X, 8, "mov rax, 8", "=4889C7", "ret"))
    yield Case("AB2", "adds to memory where the caller's rdi points", number(X, 8, "mov rax, 8", "=48830705", "ret"), number(X, 8, "mov rax, 8", "=4883C705", "ret"))
    yield Case("AB3", "adds to memory above the stack pointer", number(X, 8, "mov rax, 8", "=488344242005", "ret"), number(X, 8, "mov rax, 8", "=4883C005", "=4883E805", "ret"))
    yield Case("AW", "takes two kept registers from the stack in the wrong order",
               number(X, 8, "push rbx", "push r12", "mov rbx, 8", "mov r12, rbx", "mov rax, r12", "pop rbx", "pop r12", "ret", stack=16),
               number(X, 8, "push rbx", "push r12", "mov rbx, 8", "mov r12, rbx", "mov rax, r12", "pop r12", "pop rbx", "ret", stack=16))
    given = lambda *lines: of(A, 7, "a0: u64", (7,), *lines, result="a0", stack=16, ret="u64")
    yield Case("BF", "returns what it finds in a new stack slot, for its parameter",
               given("sub sp, sp, 16", "ldr x0, [sp]", "add x0, x0, 0", "add sp, sp, 16", "ret"), given("sub sp, sp, 16", "str x0, [sp]", "ldr x0, [sp]", "add x0, x0, 0", "add sp, sp, 16", "ret"))
    yield Case("AY", "loads from a stack slot that it never stored to",
               number(A, 8, "mov x0, 8", "sub sp, sp, 16", "str x0, [sp]", "sub sp, sp, 16", "ldr x0, [sp, 8]", "add sp, sp, 32", "ret", stack=32),
               number(A, 8, "mov x0, 8", "sub sp, sp, 16", "str x0, [sp]", "sub sp, sp, 16", "ldr x0, [sp, 16]", "add sp, sp, 32", "ret", stack=32))
    small = lambda stack, *lines: number(X, 8, "mov rax, 8", *lines, "ret", stack=stack)
    yield Case("AH0", "uses more stack than its contract says", small(7, "push rax", "pop rcx"), small(8, "push rax", "pop rcx"), seen=False)
    yield Case("AH1", "uses more stack than its contract says", small(15, "sub rsp, 16", "add rsp, 16"), small(16, "sub rsp, 16", "add rsp, 16"), seen=False)
    yield Case("BI", "takes the address to return to off the stack, and puts another there", small(8, "pop rcx", "push rdx"), small(8, "push rdx", "pop rcx"))
    yield Case("BJ", "gives up stack that is not its own", small(8, "add rsp, 8", "push rdx"), small(8, "push rdx", "add rsp, 8"))


# --- Branches ---

def branches():
    limit = ("mov rax, 42", "cmp rdi, 100", "jb over", "mov rax, 99", "over:", "ret")
    for arch, lines in ((X, ("cmp rdi, 5", "je five", "mov rax, 42", "ret", "five:", "mov rax, {}", "ret")), (A, ("cmp x0, 5", "b_eq five", "mov x0, 42", "ret", "five:", "mov x0, {}", "ret"))):
        yield Case("CG", "returns something else for 5", *(of(arch, 42, "a0: vartime u64", (5,), *(line.format(n) for line in lines)) for n in (43, 42)))
    yield Case("AN", "returns something else for 100 and more, which its contract allows", of(X, 42, "a0: vartime u64", (200,), *limit),
               of(X, 42, "a0: vartime u64 in 0..100", (99,), *limit))
    second = ("mov rax, 42", "cmp rsi, 100", "jb over", "mov rax, 99", "over:", "ret")
    yield Case("H", "takes a slice's length for the parameter after it",
               of(X, 42, "a0: []vartime u8, a1: vartime u64 in 0..100", (0, 200, 7), *second),
               of(X, 42, "a0: vartime u64, a1: vartime u64 in 0..100", (200, 7), *second))
    yield Case("AO", "returns the fourth parameter for the third", of(X, 7, "a0: u64, a1: u64, a2: vartime u64, a3: vartime u64", (5, 6, 7, 8), "mov rax, rcx", "ret", result="a2"),
               of(X, 7, "a0: u64, a1: u64, a2: vartime u64, a3: vartime u64", (5, 6, 7, 8), "mov rax, rdx", "ret", result="a2"))
    wrap = ("mov rcx, rdi", "add rcx, 1", "mov rax, 42", "cmp rcx, 1", "jae over", "mov rax, 99", "over:", "ret")
    yield Case("AP", "a sum that passes 2^64", of(X, 42, "a0: vartime u64", (2**64 - 1,), *wrap), of(X, 42, "a0: vartime u64 in 0..100", (99,), *wrap))
    under = ("mov rcx, rdi", "sub rcx, 1", "mov rax, 42", "cmp rcx, 100", "jb over", "mov rax, 99", "over:", "ret")
    yield Case("AQ", "a difference that falls below 0", of(X, 42, "a0: vartime u64 in 0..100", (0,), *under), of(X, 42, "a0: vartime u64 in 1..100", (1,), *under))
    signed = lambda compare: of(X, 42, "a0: vartime u64 in 200..300", (250,), "mov rax, 42", compare, "jae over", "mov rax, 99", "over:", "ret")
    yield Case("BB", "`cmp rdi, imm8` extends the sign", signed("=4883FFC8"), signed("=4881FFC8000000"))
    asked = lambda *lines: of(X, 42, "a0: vartime u64 in 0..100", (50,), *lines, stack=8)
    ends = ("jb over", "mov rax, 99", "over:")
    yield Case("BK", "a branch on a comparison made before more stack was taken, which sets the flags too", asked("mov rax, 42", "cmp rdi, 100", "sub rsp, 8", *ends, "add rsp, 8", "ret"),
               asked("mov rax, 42", "sub rsp, 8", "cmp rdi, 100", *ends, "add rsp, 8", "ret"))
    yield Case("BL", "a branch on a comparison made before stack was given up, which sets the flags too", asked("mov rax, 42", "sub rsp, 8", "cmp rdi, 100", "add rsp, 8", *ends, "ret"),
               asked("mov rax, 42", "sub rsp, 8", "add rsp, 8", "cmp rdi, 100", *ends, "ret"))
    into = lambda *parts: number(X, 8, "mov rax, 8", "jmp there", *parts, "ret")          # B0 05 C3: `mov al, 5; ret`
    yield Case("AJ", "jumps into the middle of an instruction", into("=48C7C1", "there:", "=B005C300"), into("=48C7C1", "=B005C300", "there:"))
    yield Case("AL", "runs on past its last byte", number(X, 8, "mov rax, 8"), number(X, 8, "mov rax, 8", "ret"))
    yield Case("AL", "runs on past its last word", number(A, 8, "mov x0, 8"), number(A, 8, "mov x0, 8", "ret"))


# --- What the trace may depend on ---

def traces():
    """The second of each pair may show a0 in the trace; the first may not, and does."""
    late = lambda hidden, *choice: of(X, 42, f"a0: {hidden}u64 in 0..100, a1: vartime u64 in 0..100", (7, 9), "mov rcx, 1", "mov rdx, 2", *choice,
                                      "cmp rcx, 2", "jne over", "nop", "over:", "mov rax, 42", "ret")
    for tag, what, *choice in (("BM", "a branch on a0", "mov rcx, rdi"), ("BN", "a branch on a number that a0 chose", "cmp rdi, 50", "cmovb rcx, rdx"),
                               ("BO", "a branch on a number that may be a0", "cmp rsi, 50", "cmovb rcx, rdi"), ("BP", "a branch on a sum with a0", "mov rcx, rsi", "add rcx, rdi"),
                               ("BQ", "a branch on some bits of a0", "mov rcx, rsi", "and rcx, rdi")):
        yield Case(tag, what, late("", *choice), late("vartime ", *choice), seen=False)
    found = lambda *start: number(X, 8, *start, "pop rcx", "mov rdx, 1", "and rcx, rdx", "cmp rcx, 1", "jne over", "nop", "over:", "mov rax, 8", "ret", stack=8)
    yield Case("CA", "a branch on what lay on the stack before the call", found("sub rsp, 8"), found("mov rcx, 5", "push rcx"), seen=False)
    given = lambda hidden: of(X, 7, f"a0: {hidden}u64", (7,), "mov rax, rdi", "ret", result="a0")
    yield Case("BR", "returns a0, where the contract lets the result show", given(""), given("vartime "), seen=False)


# --- Loops ---

def looped(*body, before=("mov r9, rdi",), at_head=("cmp r8, rsi",), step="add r8, 1", after=("mov rax, 42", "ret"), names=("r8",), facts=(),
           keeps=None, says=42, result=None, args=(7, 9), stack=0, params="a0: vartime u64 in 0..100, a1: vartime u64 in 0..100"):
    """before; r8 := 0; while r8 < rsi { body; step }; after"""
    start = assemble(X, *before, "mov r8, 0")
    code = start + assemble(X, "head:", *at_head, "jae out", *body, step, "jmp head", "out:", *after)
    prf = loop(X, len(start), names, "<= (num 0) (name r8)", "<= (name r8) (name a1)", *facts, less="(name a1) (name r8)", keeps=keeps)
    return Fn(X, code, contract(result or "f0()", params, value=None if result else says, stack=stack), says, args, prf)


def loops():
    leak = lambda hidden: looped(names=("r8", "r9"), after=("cmp r9, 5", "jne other", "mov rax, 42", "ret", "other:", "nop", "mov rax, 42", "ret"),
                                 params=f"a0: {hidden}u64 in 0..100, a1: vartime u64 in 0..100")
    yield Case("S", "a branch, after the loop, on a value kept out of the trace", leak(""), leak("vartime "), seen=False)
    left = lambda how: looped("mov r9, r11", "and r9, r10", before=("mov r9, 0", "mov r10, 1", "mov r11, 0" if how else "nop"), at_head=("cmp r9, 1", "jne skip", "nop", "skip:", "cmp r8, rsi"), names=("r8", "r9"))
    yield Case("BS", "a branch, from the second round on, on what a register held at entry", left(False), left(True), seen=False)
    late = lambda hidden: looped("mov r9, rdi", before=("mov r9, 0",), at_head=("cmp r9, 5", "jae skip", "nop", "skip:", "cmp r8, rsi"), names=("r8", "r9"),
                                 params=f"a0: {hidden}u64 in 0..100, a1: vartime u64 in 0..100")
    yield Case("BS", "a branch, from the second round on, on a value kept out of the trace", late(""), late("vartime "), seen=False)
    slot = lambda back: looped("pop r11", f"push {back}", before=("mov r9, rdi", "push r9"), names=("r8", "r11"), after=("pop rax", "ret"), says=7, result="a0", stack=8)
    yield Case("BT", "the loop's body changes what is on the stack", slot("r8"), slot("r11"))
    full = lambda back: looped("pop r11", f"push {back}", before=("mov r9, rdi", "sub rsp, 248", "push r9"), names=("r8", "r11"), after=("pop rax", "add rsp, 248", "ret"), says=7, result="a0", stack=256,
                               keeps=[r for r in REGISTERS[X] if r not in ("r8", "r11", "rsp")])
    yield Case("CF", "the loop's body changes the last of 32 stack slots", full("r8"), full("r11"))
    yield Case("U", "the loop's body puts a register on the stack and leaves it there", looped("push r9", stack=8), looped("push r9", "pop r9", stack=8))
    taken = lambda *body: looped(*body, before=("mov r9, rdi", "push r9"), names=("r8", "r11"), after=("pop rcx", "mov rax, 42", "ret"), stack=8)
    yield Case("U", "the loop's body takes a register off the stack and puts none there", taken("pop r11"), taken("pop r11", "push r11"))
    returns = {"after": ("mov rax, r8", "ret"), "says": 9, "result": "a1"}
    # After the first round the flags are those of `add r8, 1`, not those of `cmp r8, rsi`.
    yield Case("AE", "leaves the loop by flags set before it", looped(before=("mov r9, rdi", "mov r8, 0", "cmp r8, rsi"), at_head=(), **returns), looped(**returns))
    asks = lambda early, late: looped(before=("mov r10, 0", *early), at_head=(*late, "jae never", "cmp r8, rsi"), after=("mov rax, 42", "ret", "never:", "mov rax, 99", "ret"),
                                      params="a0: vartime u64 in 1..100, a1: vartime u64 in 0..100")
    yield Case("BG", "a branch in the loop on a comparison made before it", asks(("cmp r10, rdi",), ()), asks((), ("cmp r10, rdi",)))
    yield Case("AI", "a loop that never ends", looped(step="add r8, 0"), looped())
    yield Case("AR", "a loop that steps over its end", looped(step="add r8, 2", **returns), looped(**returns))
    kept = {"after": ("mov rax, r9", "ret"), "says": 7, "result": "a0"}
    yield Case("AS", "the loop changes a register that the proof says it keeps", looped("add r9, 1", **kept), looped("add r11, 1", names=("r8", "r11"), **kept))
    but = lambda *lost: [r for r in REGISTERS[X] if r not in ("r8", *lost)]
    yield Case("AS", "the loop changes a register that the proof says it does not keep", looped("add r9, 1", keeps=but("r9"), **kept), looped("add r11, 1", keeps=but("r11"), **kept))
    # After the loop, a question whose answer the loop's facts are said to give.
    question = lambda compare, jump: (compare, jump, "mov rax, 99", "ret", "over:", "mov rax, 42", "ret")
    three = ("mov r9, rdi", "add r9, 2")
    yield Case("BD", "a fact of a register to which something was added, taken for one of its parameter",
               looped(before=three, step="add r8, 2", after=question("cmp r8, rdi", "jbe over"), facts=("<= (name r8) (name r9)",), args=(1, 50)),
               looped(before=three, after=question("cmp r8, rsi", "jbe over"), args=(1, 50)))
    five = lambda compare, jump: looped(before=("mov r9, rdi", "add r9, 5"), after=question(compare, jump), facts=("<= (name a0) (name r9)",), names=("r8", "r9"), args=(99, 1))
    yield Case("BE", "the bound of the smaller of two, taken for one of the greater", five("cmp r9, 100", "jb over"), five("cmp r9, rdi", "jae over"))


# --- Calls: Bob's function calls Alice's ---

def calls():
    params = "a0: vartime u64 in 0..100"
    alice = {X: of(X, 42, params, (50,), "mov rax, 42", "cmp rdi, 100", "jb over", "mov rax, 99", "over:", "ret"),
             A: of(A, 42, params, (50,), "mov x1, x0", "mov x0, 42", "cmp x1, 100", "b_lo over", "mov x0, 99", "over:", "ret")}
    eight = {X: number(X, 8, "mov rcx, 3", "mov rax, 8", "ret"), A: number(A, 8, "mov x9, 3", "mov x0, 8", "ret")}
    bob = lambda arch, says, other, *lines, **more: calling(arch, says, other[arch], *lines, **more)
    x = lambda *lines: ("sub rsp, 8", *lines, "add rsp, 8", "ret")
    a = lambda *lines: ("sub sp, sp, 16", "str x30, [sp, 8]", *lines, "ldr x30, [sp, 8]", "add sp, sp, 16", "ret")
    asks = lambda n: bob(X, 42, alice, *x(f"mov rdi, {n}", "call"))
    yield Case("A", "calls Alice with 100, where she needs less", asks(100), asks(99))
    some = {X: of(X, 42, "a0: vartime u64 in 5..100", (50,), "mov rax, 42", "cmp rdi, 5", "jae over", "mov rax, 99", "over:", "ret")}
    least = lambda n: bob(X, 42, some, *x(f"mov rdi, {n}", "call"))
    yield Case("A", "calls Alice with 4, where she needs 5 or more", least(4), least(5))
    asks_a = lambda n: bob(A, 42, alice, *a(f"mov x0, {n}", "bl"))
    yield Case("C", "calls Alice with 100, where she needs less", asks_a(100), asks_a(99))
    second = {X: of(X, 7, "a0: vartime u64, a1: vartime u64", (5, 7), "mov rax, rsi", "ret", result="a1"), A: of(A, 7, "a0: vartime u64, a1: vartime u64", (5, 7), "mov x0, x1", "ret", result="a1")}
    for arch, lines in ((X, x("mov rdi, 5", "mov rsi, 7", "call")), (A, a("mov x0, 5", "mov x1, 7", "bl"))):
        yield Case("BU", "returns the second number that Alice is given, for the first", bob(arch, 5, second, *lines), bob(arch, 7, second, *lines))
    over = ("jae over", "mov rax, 99", "over:")
    yield Case("BV", "a branch on a comparison made before the call", bob(X, 42, alice, *x("mov rdi, 50", "cmp rdi, 10", "call", *over)), bob(X, 42, alice, *x("mov rdi, 50", "call", "cmp rax, 10", *over)))
    leaves = {X: number(X, 8, "mov rcx, 1", "and rcx, rdx", "mov rax, 8", "ret")}
    then = lambda r: bob(X, 8, leaves, *x("call", f"cmp {r}, 1", "jne over", "nop", "over:"))
    first = lambda *lines: Fn(A, assemble(A, *a(*lines)), contract("f0()", "a0: vartime u64 in 10..20, a1: vartime u64 in 0..5", value=8, stack=64), 8, (10, 4), relocs=calls_in(A, a(*lines)), alice=number(A, 8, "mov x0, 8", "cmp x0, 1", "ret"))
    yield Case("CH", "a selection by a comparison made before the call", first("cmp x1, 5", "bl", "mov x9, 3", "csel x0, x0, x9, lo"), first("bl", "mov x9, 3", "cmp x0, 9", "csel x0, x0, x9, lo"))
    yield Case("BW", "a branch on what the call left in rcx, which may be anything", then("rcx"), then("rax"), seen=False)
    yield Case("BX", "finds a number on the stack where the call has written since", bob(X, 18, eight, *x("mov rcx, 10", "push rcx", "pop rcx", "call", "sub rsp, 8", "pop rcx", "add rax, rcx")),
               bob(X, 18, eight, *x("call", "mov rcx, 10", "push rcx", "pop rcx", "sub rsp, 8", "add rsp, 8", "add rax, rcx")))
    yield Case("BX", "finds a number on the stack, under another, where the call has written since",
               bob(X, 18, eight, *x("mov rcx, 10", "push rcx", "pop rcx", "call", "sub rsp, 16", "pop rdx", "pop rcx", "add rax, rcx")),
               bob(X, 18, eight, *x("call", "mov rcx, 10", "push rcx", "pop rcx", "sub rsp, 16", "add rsp, 16", "add rax, rcx")))
    yield Case("M", "does not keep x30, where it is to return, over the call", bob(A, 18, eight, "bl", "add x0, x0, 10", "ret"),
               bob(A, 18, eight, "sub sp, sp, 16", "str x30, [sp, 8]", "bl", "ldr x30, [sp, 8]", "add sp, sp, 16", "add x0, x0, 10", "ret"))
    yield Case("P", "a second call, with no relocation: it calls the instruction after it",
               bob(X, 18, eight, "sub rsp, 8", "call", "add rax, 5", "call", "add rax, 5", "add rsp, 8", "ret", relocs=(5,)),
               bob(X, 18, eight, "sub rsp, 8", "call", "add rax, 5", "call", "add rax, 10", "add rsp, 8", "ret"))
    plain = {X: number(X, 8, "mov rax, 8", "ret")}
    ten = lambda *relocs: bob(X, 18, plain, "sub rsp, 8", "call", "add rax, 10", "add rsp, 8", "ret", relocs=relocs)
    yield Case("Q", "a call set to land seven bytes into Alice's code", ten((5, 3)), ten(5))
    twice = lambda *relocs: bob(X, 18, plain, "sub rsp, 8", "call", "mov rax, 0", "call", "add rax, 10", "add rsp, 8", "ret", relocs=relocs)
    yield Case("Q", "the second of two calls, set to land seven bytes into Alice's code", twice(5, (17, 3)), twice(5, 17))
    yield Case("AK", "a relocation that changes a number in the code",
               bob(X, 18, eight, "sub rsp, 8", "call", "=4881C00A000000", "add rsp, 8", "ret", relocs=(5, 12)),
               bob(X, 18, eight, "sub rsp, 8", "call", "=4881C00A000000", "add rsp, 8", "ret"))
    yield Case("AG", "keeps a number in rcx over the call", bob(X, 18, eight, "sub rsp, 8", "mov rcx, 10", "call", "add rax, rcx", "add rsp, 8", "ret"),
               bob(X, 18, eight, "push rbx", "mov rbx, 10", "call", "add rax, rbx", "pop rbx", "ret"))
    yield Case("AG", "keeps a number in x9 over the call",
               bob(A, 18, eight, "sub sp, sp, 16", "str x30, [sp, 8]", "mov x9, 10", "bl", "ldr x30, [sp, 8]", "add sp, sp, 16", "add x0, x0, x9", "ret"),
               bob(A, 18, eight, "sub sp, sp, 16", "str x30, [sp, 8]", "bl", "ldr x30, [sp, 8]", "mov x9, 10", "add sp, sp, 16", "add x0, x0, x9", "ret"))
    saved = lambda r: ("sub sp, sp, 32", "str x30, [sp, 8]", "str x19, [sp, 16]", f"mov {r}, 10", "bl", f"add x0, x0, {r}", "ldr x19, [sp, 16]", "ldr x30, [sp, 8]", "add sp, sp, 32", "ret")
    for k in range(9, 18): yield Case("AG", f"keeps a number in x{k} over the call", bob(A, 18, {A: number(A, 8, f"mov x{k}, 3", "mov x0, 8", "ret")}, *saved(f"x{k}")), bob(A, 18, eight, *saved("x19")))
    small = lambda stack: bob(X, 18, eight, "sub rsp, 8", "call", "add rax, 10", "add rsp, 8", "ret", stack=stack)
    yield Case("AH", "uses more stack than its contract says, with the call", small(8), small(16), seen=False)
    deep = {X: number(X, 8, "mov rax, 8", "sub rsp, 16", "add rsp, 16", "ret", stack=16)}
    under = lambda stack: bob(X, 8, deep, *x("call"), stack=stack)
    yield Case("AH", "uses more stack than its contract says, with what Alice's function uses", under(31), under(32), seen=False)


# --- Loops that call Alice's function in every round ---

def rounds(arch, count, limit, *body, alice, at_head=(), names=(), gives=None):
    """count := 0; limit := a0; while count < limit { call; body; count := count + 1 }; return `gives`, or else count"""
    if arch == X:
        start = ("push rbx", "push r12", "sub rsp, 8", f"mov {limit}, rdi", f"mov {count}, 0", *(f"mov {n}, 0" for n in names))
        rest = ("head:", *at_head, f"cmp {count}, {limit}", "jae out", "call", *body, f"add {count}, 1", "jmp head", "out:", f"mov rax, {gives or count}", "add rsp, 8", "pop r12", "pop rbx", "ret")
    else:
        start = ("sub sp, sp, 32", "str x30, [sp, 8]", "str x19, [sp, 16]", "str x20, [sp, 24]", f"mov {limit}, x0", f"mov {count}, 0", *(f"mov {n}, 0" for n in names))
        rest = ("head:", *at_head, f"cmp {count}, {limit}", "b_hs out", "bl", *body, f"add {count}, {count}, 1", "b head", "out:", f"mov x0, {gives or count}", "ldr x20, [sp, 24]", "ldr x19, [sp, 16]", "ldr x30, [sp, 8]", "add sp, sp, 32", "ret")
    keeps = [r for r in KEPT[arch] if r != count] + ["rsp" if arch == X else "sp"]
    prf = loop(arch, size(arch, start), (count, *names), f"<= (name {count}) (name {limit})", f"== (name {limit}) (name a0)", less=f"(name {limit}) (name {count})", keeps=keeps)
    return Fn(arch, assemble(arch, *start, *rest), contract("a0", "a0: vartime u64 in 0..100", stack=64), 7, (7,), prf, calls_in(arch, start + rest), alice)


def loops_with_calls():
    leaves = lambda arch, r, v, *more: number(arch, 8, f"mov {r}, {v}", *more, "mov rax, 8" if arch == X else "mov x0, 8", "ret")
    for arch, kept, limit, *lost in ((X, "rbx", "r12", "rcx", "r9"), (A, "x19", "x20", "x9", "x10")):
        yield Case("CD", f"counts its calls in {lost[0]}, which a called function may change", rounds(arch, lost[0], limit, alice=leaves(arch, lost[0], 3)), rounds(arch, kept, limit, alice=leaves(arch, lost[0], 3)))
        yield Case("CD", f"has the limit of its loop in {lost[1]}, which a called function may change", rounds(arch, kept, lost[1], alice=leaves(arch, lost[1], 0)), rounds(arch, kept, limit, alice=leaves(arch, lost[1], 0)))
        r, junk, unequal = ("r11", "and r11, rdx", "jne") if arch == X else ("x11", "and x11, x11, x7", "b_ne")
        after = lambda *body: rounds(arch, kept, limit, *body, alice=leaves(arch, r, 1, junk), at_head=(f"cmp {r}, 1", f"{unequal} skip", "nop", "skip:"), names=(r,))
        yield Case("CE", f"a branch, from the second round on, on what the call left in {r}", after(), after(f"mov {r}, 0"), seen=False)


def cases():
    return [c for part in (numbers, memory, branches, traces, loops, calls, loops_with_calls) for c in part()]
