"""For the tests of `./accord-verify-ode`: objects of one function, and machine code run on this processor.

`write_object` makes the file that `fn_object_spec.ode` describes. `Runner` calls code the way a C caller does, with a
known number in every register, in a process of its own, and says what came of it.
"""
import ctypes
import importlib.util
import platform
import signal
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
for d in ("lang", "proof-core", "arm64", "core"):
    if str(ROOT / d) not in sys.path:
        sys.path.insert(0, str(ROOT / d))
import delivered
import ode_audit  # noqa: E402
from by_hash import by_hash  # noqa: E402
import ode_canon  # noqa: E402

MACHINES = {"x86_64": 62, "arm64": 183}
HOST = {"x86_64": "x86_64", "amd64": "x86_64", "arm64": "arm64", "aarch64": "arm64"}[platform.machine().lower()]


def contract(result, params="", ret="vartime u64", stack=0, value=None):
    """The canonical text of a contract. `value`: what `f0()` is, if `result` uses it."""
    spec = f"spec fn f0() -> u64\n{{\n    {value}\n}}\n\n" if value is not None else ""
    text = f"{spec}contract ({params}) -> {ret} {{\n    ensures result == {result}\n    stack({stack})\n}}\n"
    return text.encode()


def name_of(acc):
    return ode_canon.blake3_b32(acc)


def proof(*lines):
    return ("for accord_x\n" + "".join(line + "\n" for line in lines)).encode()


def write_object(arch, code, acc, prf=proof(), called=None, relocs=()):
    """`called`: the contract of the one function it calls. `relocs`: where its calls keep their displacement (x86-64) or
    stand (AArch64); or, for a call set wrongly on purpose, (where, what to add); or the bytes that say so."""
    c = 0 if called is None else 1
    kind, usual = (4, -4) if arch == "x86_64" else (283, 0)
    rela = relocs if isinstance(relocs, bytes) else b"".join(struct.pack("<QQq", at, (2 << 32) | kind, add)
                                                             for at, add in ((r, usual) if isinstance(r, int) else r for r in relocs))
    syms = bytes(24) + struct.pack("<IBBHQQ", 1, 0x12, 0, 1, 0, len(code))
    strs = b"\0accord_" + name_of(acc).encode() + b"\0"
    if c:
        syms += struct.pack("<IBBHQQ", 61, 0x10, 0, 0, 0, 0)
        strs += b"accord_" + name_of(called).encode() + b"\0"
    names = (b".text", b".note.GNU-stack") + (b".rela.text",) * c + (b".symtab", b".strtab", b".shstrtab", b".accord", b".accord.proof")
    shstr = b"\0" + b"".join(n + b"\0" for n in names)
    #            type flags  link   info align entry body
    rows = [(1, 6, 0, 0, 16, 0, code), (1, 0, 0, 0, 1, 0, b"")] + [(4, 0x40, 4, 1, 8, 24, rela)] * c + [
        (2, 0, 4 + c, 1, 8, 24, syms), (3, 0, 0, 0, 1, 0, strs), (3, 0, 0, 0, 1, 0, shstr), (1, 0, 0, 0, 1, 0, acc), (1, 0, 0, 0, 1, 0, prf)]
    body, heads = bytearray(64), bytes(64)
    for n, (kind, flags, link, info, align, entry, part) in zip(names, rows):
        body += bytes(-len(body) % align)
        heads += struct.pack("<IIQQQQIIQQ", shstr.index(b"\0" + n + b"\0") + 1, kind, flags, 0, len(body), len(part), link, info, align, entry)
        body += part
    body += bytes(-len(body) % 8)
    body[:64] = b"\x7fELF\2\1\1" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", 1, MACHINES[arch], 1, 0, 0, len(body), 0, 64, 0, 0, 64, 8 + c, 5 + c)
    return bytes(body) + heads


def link(obj, other=None):
    """The code of an object, or of two: the first and the one it calls, the way a linker sets the calls."""
    e = delivered.parse_elf64(obj)
    code = bytearray(e["by_name"][".text"][0]["body"])
    if other is not None:
        code += bytes(-len(code) % 16)
        o = delivered.parse_elf64(other)
        start = len(code) + next(s["value"] for s in o["symbols"] if s["bind"] == 1)
        code += o["by_name"][".text"][0]["body"]
        for at, info, add in struct.iter_unpack("<QQq", e["by_name"][".rela.text"][0]["body"]):
            if info & 0xFFFFFFFF == 283:
                word, = struct.unpack_from("<I", code, at)
                struct.pack_into("<I", code, at, word | ((start + add - at) // 4) & 0x3FFFFFF)
            else:
                struct.pack_into("<i", code, at, start + add - at)
    return bytes(code)


RUNNER = r"""
#define _DARWIN_C_SOURCE
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#define NAME(x) "_" #x
#else
#define NAME(x) #x
#endif

/* Code, in memory it can be run from. */
void *load(const uint8_t *code, uint64_t n) {
#ifdef __APPLE__
    void *p = mmap(0, n, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (p == MAP_FAILED) return 0;
    pthread_jit_write_protect_np(0); memcpy(p, code, n); pthread_jit_write_protect_np(1);
    sys_icache_invalidate(p, n);
#else
    void *p = mmap(0, n, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return 0;
    memcpy(p, code, n); __builtin___clear_cache((char *)p, (char *)p + n);
#endif
    return p;
}

/* enter(code, args, junk, out): args[0..4] are passed; every other register holds junk + its number.
   out[0]: what came back; out[1]: 1 if the registers to be kept and the stack pointer are as before. */
void enter(void *code, const uint64_t *args, uint64_t junk, uint64_t *out);
#ifdef __x86_64__
__asm__(".text\n.globl " NAME(enter) "\n" NAME(enter) ":\n"
  "push %rbp\npush %rbx\npush %r12\npush %r13\npush %r14\npush %r15\nsub $40, %rsp\n"
  "mov %rdi, 0(%rsp)\nmov %rdx, 8(%rsp)\nmov %rcx, 16(%rsp)\nmov %rsp, 24(%rsp)\n"
  "lea 3(%rdx), %rbx\nlea 5(%rdx), %rbp\nlea 8(%rdx), %r8\nlea 9(%rdx), %r9\nlea 10(%rdx), %r10\nlea 11(%rdx), %r11\n"
  "lea 12(%rdx), %r12\nlea 13(%rdx), %r13\nlea 14(%rdx), %r14\nlea 15(%rdx), %r15\nmov %rdx, %rax\n"
  "mov 0(%rsi), %rdi\nmov 16(%rsi), %rdx\nmov 24(%rsi), %rcx\nmov 8(%rsi), %rsi\n"
  "call *0(%rsp)\n"
  "mov 16(%rsp), %rcx\nmov %rax, 0(%rcx)\nmov 8(%rsp), %rdx\nxor %eax, %eax\n"
  "sub %rdx, %rbx\ncmp $3, %rbx\njne 1f\nsub %rdx, %rbp\ncmp $5, %rbp\njne 1f\nsub %rdx, %r12\ncmp $12, %r12\njne 1f\n"
  "sub %rdx, %r13\ncmp $13, %r13\njne 1f\nsub %rdx, %r14\ncmp $14, %r14\njne 1f\nsub %rdx, %r15\ncmp $15, %r15\njne 1f\n"
  "cmp %rsp, 24(%rsp)\njne 1f\nmov $1, %eax\n1: mov %rax, 8(%rcx)\n"
  "add $40, %rsp\npop %r15\npop %r14\npop %r13\npop %r12\npop %rbx\npop %rbp\nret\n");
#else
__asm__(".text\n.p2align 4\n.globl " NAME(enter) "\n" NAME(enter) ":\n"
  "stp x29, x30, [sp, #-128]!\nstp x19, x20, [sp, #16]\nstp x21, x22, [sp, #32]\nstp x23, x24, [sp, #48]\n"
  "stp x25, x26, [sp, #64]\nstp x27, x28, [sp, #80]\nstp x2, x3, [sp, #96]\nmov x16, x0\nmov x17, x1\nmov x9, sp\nstr x9, [sp, #112]\n"
  "add x4, x2, #4\nadd x5, x2, #5\nadd x6, x2, #6\nadd x7, x2, #7\nadd x8, x2, #8\nadd x9, x2, #9\nadd x10, x2, #10\nadd x11, x2, #11\n"
  "add x12, x2, #12\nadd x13, x2, #13\nadd x14, x2, #14\nadd x15, x2, #15\nadd x19, x2, #19\nadd x20, x2, #20\nadd x21, x2, #21\n"
  "add x22, x2, #22\nadd x23, x2, #23\nadd x24, x2, #24\nadd x25, x2, #25\nadd x26, x2, #26\nadd x27, x2, #27\nadd x28, x2, #28\nadd x29, x2, #29\n"
  "ldp x2, x3, [x17, #16]\nldp x0, x1, [x17]\nblr x16\n"
  "ldp x10, x11, [sp, #96]\nstr x0, [x11]\nmov x12, #0\n"
  "sub x19, x19, x10\ncmp x19, #19\nb.ne 1f\nsub x20, x20, x10\ncmp x20, #20\nb.ne 1f\nsub x21, x21, x10\ncmp x21, #21\nb.ne 1f\n"
  "sub x22, x22, x10\ncmp x22, #22\nb.ne 1f\nsub x23, x23, x10\ncmp x23, #23\nb.ne 1f\nsub x24, x24, x10\ncmp x24, #24\nb.ne 1f\n"
  "sub x25, x25, x10\ncmp x25, #25\nb.ne 1f\nsub x26, x26, x10\ncmp x26, #26\nb.ne 1f\nsub x27, x27, x10\ncmp x27, #27\nb.ne 1f\n"
  "sub x28, x28, x10\ncmp x28, #28\nb.ne 1f\nsub x29, x29, x10\ncmp x29, #29\nb.ne 1f\nldr x13, [sp, #112]\nmov x14, sp\ncmp x13, x14\nb.ne 1f\n"
  "mov x12, #1\n1: str x12, [x11, #8]\nldp x19, x20, [sp, #16]\nldp x21, x22, [sp, #32]\nldp x23, x24, [sp, #48]\n"
  "ldp x25, x26, [sp, #64]\nldp x27, x28, [sp, #80]\nldp x29, x30, [sp], #128\nret\n");
#endif

/* 0: it returned and kept what it has to keep. 1: it returned and did not. 2: it died of the signal in *result, SIGVTALRM if
   it did not return in a second of its own time. 3: it could not be run. The child makes the memory for its code itself: on macOS
   one child in 500 dies of SIGBUS in memory that its parent made. */
int run(const uint8_t *code, uint64_t n, const uint64_t *args, uint64_t junk, uint64_t *result) {
    static uint64_t *out;
    if (!out) out = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
    pid_t child = fork();
    if (child < 0) return 3;
    if (!child) {
        for (int s = 1; s < 32; s++) signal(s, SIG_DFL);
        struct itimerval second = {{0, 0}, {1, 0}};
        void *p = load(code, n);
        if (!p || setitimer(ITIMER_VIRTUAL, &second, 0)) _exit(1);
        enter(p, args, junk, out);
        _exit(0);
    }
    int status;
    while (waitpid(child, &status, 0) != child) { }
    if (WIFSIGNALED(status)) { *result = WTERMSIG(status); return 2; }
    if (WEXITSTATUS(status)) return 3;
    *result = out[0];
    return out[1] ? 0 : 1;
}
"""


class Runner:
    def __init__(self, folder):
        src, lib = Path(folder) / "runner.c", Path(folder) / "runner.so"
        src.write_text(RUNNER)
        subprocess.run(["cc", "-O1", "-shared", "-fPIC", "-o", str(lib), str(src)], check=True)
        self.lib = ctypes.CDLL(str(lib))
        self.lib.load.restype = ctypes.c_void_p
        self.lib.load.argtypes = [ctypes.c_char_p, ctypes.c_uint64]
        self.lib.run.argtypes = [ctypes.c_char_p, ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64), ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]

    def load(self, code):
        at = self.lib.load(code, len(code))
        if not at:
            raise OSError("no memory to run code from")
        return at

    def call(self, code, args=(), junk=0x1000):
        """What the code returns, or what goes wrong with it."""
        given, result = (ctypes.c_uint64 * 4)(*args, *([junk + 0x70 + k for k in range(4 - len(args))])), ctypes.c_uint64()
        how = self.lib.run(code, len(code), given, junk, ctypes.byref(result))
        if how == 3: raise OSError("the code cannot be run here")
        if how == 2: return "never returns" if result.value == signal.SIGVTALRM else f"dies of signal {result.value}"
        return "changes a kept register" if how == 1 else result.value


def entry_of(runner, packed):
    """Where the function of an object packed for this processor starts, in memory it can be called in."""
    code, start = delivered.File.of(packed).placed()
    return runner.load(code) + start


def probe(runner, source, name="probe"):
    """Where the function `name` of an Ode source starts, which may use the files of this folder: packed for this processor, and loaded."""
    with tempfile.TemporaryDirectory(prefix="ode_probe_") as td:
        src = Path(td) / "probe.ode"
        src.write_text(by_hash(HERE, source))
        r = ode_audit.pack_verified(str(src), str(Path(td) / "probe.o"), fn_name=name, target=HOST, stores=[HERE], verifier="both")
        if r["verdict"] != "shown": raise AssertionError(r["errors"])
        return entry_of(runner, (Path(td) / "probe.o").read_bytes())


def asked(obj, want, called=b""):
    """What `./accord-verify-ode` reads: a line with the names of the contracts, the text of the second one, and the object."""
    return " ".join([want, name_of(called)] if called else [want]).encode() + b"\n" + called + obj


class Verifier:
    """`ode_verify`, called in this process. Says 0 if it shows that the object keeps the contract `want`, else its reason."""
    def __init__(self, runner, packed):
        self.fn = ctypes.CFUNCTYPE(None, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint64)(entry_of(runner, packed))
        self.out = ctypes.create_string_buffer(5)

    def __call__(self, obj, want, called=b""): return self.answer(asked(obj, want, called))

    def answer(self, read):
        self.fn(self.out, read, len(read))
        return said(self.out.raw)


def said(written):
    """0 for `1 00`, and n for `0 n`."""
    shown, why = written[:2], int(written[2:4])
    if len(written) != 5 or written[4:] != b"\n" or shown not in (b"1 ", b"0 ") or (shown == b"1 ") != (why == 0):
        raise ValueError(f"`accord-verify-ode` wrote {written!r}")
    return why


JUMPS = {"x86_64": {"jmp": 0xEB, "jb": 0x72, "jae": 0x73, "je": 0x74, "jne": 0x75, "jbe": 0x76, "ja": 0x77},
         "arm64": {"b": None, "b_eq": 0, "b_ne": 1, "b_hs": 2, "b_lo": 3, "b_hi": 8, "b_ls": 9}}


def jump(arch, name, by):
    """A jump to `by` bytes after its own first byte."""
    code = JUMPS[arch][name]
    if arch == "x86_64": return bytes([code, by - 2 & 255])
    word = 5 << 26 | by >> 2 & 0x3FFFFFF if code is None else 0x54 << 24 | (by >> 2 & 0x7FFFF) << 5 | code
    return word.to_bytes(4, "little")


def assemble(arch, *lines):
    """Machine code. A line is an instruction, or its bytes in hexadecimal after `=`; a label, `over:`; a jump to one,
    `jb over`; or `call`, `bl`: a call without the place it goes to, which a relocation gives."""
    if arch not in _ASM:
        spec = importlib.util.spec_from_file_location("asm_" + arch, ROOT / ("core/asm.py" if arch == "x86_64" else "arm64/asm.py"))
        _ASM[arch] = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(_ASM[arch])
    out, labels, jumps = [], {}, []
    for s in lines:
        at, name = sum(map(len, out)), s.split(" ")[0]
        if s.endswith(":"): labels[s[:-1]] = at
        elif s in ("call", "bl"): out.append(b"\xE8\0\0\0\0" if s == "call" else b"\0\0\0\x94")
        elif name in JUMPS[arch]:
            jumps.append((len(out), at, name, s.split(" ")[1]))
            out.append(jump(arch, name, 0))
        else: out.append(bytes.fromhex(s[1:]) if s.startswith("=") else _ASM[arch].instruction(s)[1])
    for k, at, name, to in jumps:
        assert arch != "x86_64" or -126 <= labels[to] - at <= 129, f"{name} {to}: too far for a jump of two bytes"
        out[k] = jump(arch, name, labels[to] - at)
    return b"".join(out)


_ASM = {}
