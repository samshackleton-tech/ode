#!/usr/bin/env python3
"""Bob's part of the program `arith-verify`: `_start` with his own `fmt_verdict`.

    python3 examples/arith/bob_runner.py x86-64 runner.o bob_fmt.o

He has Carol's contract of the program and her order for `check_stream`, and nothing of Alice's.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "lang"))

import ode_audit
import ode_exec_prove as ep
import ode_link

ORDER = HERE / "carol_arith_verify.acc"
NEEDS = ode_link.orders(HERE / "orders")

MAX_STDIN = 32768
FRAME = 32816          # [sp+0..2): out, [sp+16..17): tag, [sp+32..32816): 32784 B stdin buffer (>= 32769)
TAG_OFF = 16
BUF_OFF = 32
READ_LIM = MAX_STDIN + 1
OUT_LEN = 2

OUT_SEXPR = "(call f0 (call f1 (name stdin)))"           # as Carol's contract has it


def build_arith_start(target, stream_sym, fmt_sym):
    """Assemble Bob's zero-libc Linux `_start` for `arith-verify` (`x86-64` or `arm64`)."""
    if target == "x86-64":
        lines = [
            f"sub rsp, {FRAME}",
            "mov rbx, 0",
            ".Lread_loop:",
            "mov rax, 0",
            "mov rdi, 0",
            f"lea rsi, [rsp + {BUF_OFF}]",
            "add rsi, rbx",
            f"mov rdx, {READ_LIM}",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 0",
            "je .Lread_done",
            f"cmp rax, {READ_LIM}",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lread_loop",
            ".Lread_done:",
            f"lea rdi, [rsp + {TAG_OFF}]",
            f"lea rsi, [rsp + {BUF_OFF}]",
            "mov rdx, rbx",
            f"call {stream_sym}",
            "mov rdi, rsp",
            f"lea rsi, [rsp + {TAG_OFF}]",
            f"call {fmt_sym}",
            "mov rbx, 0",
            ".Lwrite_loop:",
            f"cmp rbx, {OUT_LEN}",
            "je .Lwrite_done",
            "mov rax, 1",
            "mov rdi, 1",
            "mov rsi, rsp",
            "add rsi, rbx",
            f"mov rdx, {OUT_LEN}",
            "sub rdx, rbx",
            "syscall",
            f"cmp rax, {OUT_LEN}",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lwrite_loop",
            ".Lwrite_done:",
            "mov rax, 231",
            "mov rdi, 0",
            "syscall",
            ".Lio_err:",
            "mov rax, 231",
            "mov rdi, 1",
            "syscall",
        ]
        where = {}
        o_bytes = ep.x86_asm.build_elf("_start", "_start", lines, [], [], where=where)
        read_pc = where[".Lread_loop"]
        write_pc = where[".Lwrite_loop"]
        loop_reg = ep._reg_idx(False, "rbx")
    elif target == "arm64":
        # 8 * 4080 + 176 = 32816 (each immediate <= 4095 and 16-byte aligned).
        lines = ["sub sp, sp, #4080"] * 8 + [
            "sub sp, sp, #176",
            "mov x19, #0",
            ".Lread_loop:",
            "mov x8, #63",
            "mov x0, #0",
            f"add x1, sp, #{BUF_OFF}",
            "add x1, x1, x19",
            f"mov x2, #{READ_LIM}",
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lread_done",
            f"mov x9, #{READ_LIM}",
            "cmp x0, x9",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lread_loop",
            ".Lread_done:",
            f"add x0, sp, #{TAG_OFF}",
            f"add x1, sp, #{BUF_OFF}",
            "mov x2, x19",
            f"bl {stream_sym}",
            "add x0, sp, #0",
            f"add x1, sp, #{TAG_OFF}",
            f"bl {fmt_sym}",
            "mov x19, #0",
            ".Lwrite_loop:",
            f"cmp x19, #{OUT_LEN}",
            "b.eq .Lwrite_done",
            "mov x8, #64",
            "mov x0, #1",
            "add x1, sp, #0",
            "add x1, x1, x19",
            f"mov x2, #{OUT_LEN}",
            "sub x2, x2, x19",
            "svc #0",
            f"cmp x0, #{OUT_LEN}",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lwrite_loop",
            ".Lwrite_done:",
            "mov x8, #94",
            "mov x0, #0",
            "svc #0",
            ".Lio_err:",
            "mov x8, #94",
            "mov x0, #1",
            "svc #0",
        ]
        where = {}
        o_bytes = ep.arm64_asm.build_elf("_start", "_start", lines, [], [], where=where)
        read_pc = where[".Lread_loop"]
        write_pc = where[".Lwrite_loop"]
        loop_reg = ep._reg_idx(True, "x19")
    else:
        raise ValueError(f"unsupported target `{target}`")

    places_by_pc = {
        read_pc: {
            "pc": read_pc,
            "nvars": 3,
            "sp_off": -FRAME,
            "failed": False,
            "stdin_eof": False,
            "keep": [ep.RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [ep.r_sub(ep.r_var(1), ep.r_var(2))],
            "stdin_pos": ep.r_var(2),
            "stdout_run": None,
            "spans": [("stdinSlice", -FRAME + BUF_OFF, ep.r_const(0), ep.r_var(2))],
            "decreases": ep.r_sub(ep.r_var(1), ep.r_var(2)),
        },
        write_pc: {
            "pc": write_pc,
            "nvars": 3,
            "sp_off": -FRAME,
            "failed": False,
            "stdin_eof": True,
            "keep": [ep.RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [ep.r_sub(ep.r_const(OUT_LEN), ep.r_var(2))],
            "stdin_pos": ep.r_var(1),
            "stdout_run": (OUT_SEXPR, OUT_LEN, ep.r_var(2)),
            "spans": [("specBytes", -FRAME, OUT_LEN, OUT_SEXPR)],
            "decreases": ep.r_sub(ep.r_const(OUT_LEN), ep.r_var(2)),
        },
    }
    return o_bytes, places_by_pc


def build_runner(target, fmt_obj):
    """Bob's part. It requires a function that keeps Carol's order for `check_stream`."""
    stream_sym, = NEEDS
    return ep.part(target, ORDER.read_bytes(), NEEDS, [fmt_obj], *build_arith_start(target, stream_sym, ep.symbol_of(fmt_obj)))


if __name__ == "__main__":
    target, out, *own = sys.argv[1:]
    print(ode_audit.format_audit_report(ode_audit.publish(out, build_runner(target, *(Path(f).read_bytes() for f in own)), requires=NEEDS)))
