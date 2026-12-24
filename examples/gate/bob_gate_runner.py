#!/usr/bin/env python3
"""Bob's part of the program `gate-check`: `_start` with two functions of his own.

    python3 examples/gate/bob_gate_runner.py x86-64 runner.o bob_copy_want.o bob_short.o

He has Carol's contract of the program and her orders for three functions, and nothing of Alice's.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "lang"))

import ode_audit
import ode_canon
import ode_exec_prove as ep
import ode_link

MAX_STDIN = 1048576
WANT_LEN = 52
OUT_LEN = 2

OUT_OFF = 0
HDR_OFF = 16
DIG_OFF = 48
COPY_OFF = 80
WANT_OFF = 144
ELF_OFF = 208
FRAME = 1048784          # 208 + 1048576 = 1048784 (16-byte aligned; arm64: 257 * 4080 + 224)
READ_LIM_ELF = MAX_STDIN - WANT_LEN + 1  # 1048525 = 16 * 65533 - 3

ELF_GATE_CID = "qmbgpheqe6sshwibfxj4farrot4jqomljy5mcx576cexdedlngkq"
B3_HDR_CID = "55aoqyakr6itzsv2cqlw5xxm6lnzwp6m2showtdwuxloge5cleba"
B32_VERDICT_CID = "2cn2ahxt2umugty2jffz6p7bcpa6e3gl2urssf5zy6fqz7qylmca"
ORDER = HERE / "carol_gate_check.acc"
_orders = ode_link.orders(HERE / "orders")
NEEDS = {symbol: _orders[symbol] for symbol in map(ode_canon.accord_symbol, (ELF_GATE_CID, B3_HDR_CID, B32_VERDICT_CID))}

VERDICT = "f0"           # the definition in Carol's contract
OUT_SEXPR = f"(call {VERDICT} (name stdin))"
WANT_SLICE_SEXPR = "(slice (name stdin) (num 0) (num 52))"


def build_gate_start(target, eg_sym, b3_sym, bv_sym, copy_sym, short_sym):
    """Assemble Bob's zero-libc Linux `_start` for `gate-check` (`x86-64` or `arm64`)."""
    if target == "x86-64":
        lines = [
            f"sub rsp, {FRAME}",
            "mov rbx, 0",
            ".Lwant_loop:",
            f"cmp rbx, {WANT_LEN}",
            "je .Lwant_done",
            "mov rax, 0",
            "mov rdi, 0",
            f"lea rsi, [rsp + {WANT_OFF}]",
            "add rsi, rbx",
            f"mov rdx, {WANT_LEN}",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 0",
            "je .Lshort",
            f"cmp rax, {WANT_LEN}",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lwant_loop",
            ".Lshort:",
            "mov rdi, rsp",
            f"call {short_sym}",
            ".Lshort_fold:",
            "jmp .Lwrite_start",
            ".Lwant_done:",
            f"lea rdi, [rsp + {COPY_OFF}]",
            f"lea rsi, [rsp + {WANT_OFF}]",
            f"call {copy_sym}",
            "mov rbx, 0",
            ".Lelf_loop:",
            "mov rax, 0",
            "mov rdi, 0",
            f"lea rsi, [rsp + {ELF_OFF}]",
            "add rsi, rbx",
            f"mov rdx, {READ_LIM_ELF}",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 0",
            "je .Lelf_done",
            f"cmp rax, {READ_LIM_ELF}",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lelf_loop",
            ".Lelf_done:",
            f"cmp rbx, {READ_LIM_ELF}",
            "jae .Lio_err",
            f"lea rdi, [rsp + {HDR_OFF}]",
            f"lea rsi, [rsp + {ELF_OFF}]",
            "mov rdx, rbx",
            f"lea rcx, [rsp + {COPY_OFF}]",
            f"call {eg_sym}",
            f"lea rdi, [rsp + {DIG_OFF}]",
            f"lea rsi, [rsp + {ELF_OFF}]",
            "mov rdx, rbx",
            f"lea rcx, [rsp + {HDR_OFF}]",
            f"call {b3_sym}",
            "mov rdi, rsp",
            f"lea rsi, [rsp + {HDR_OFF}]",
            f"lea rdx, [rsp + {DIG_OFF}]",
            f"lea rcx, [rsp + {COPY_OFF}]",
            f"call {bv_sym}",
            ".Lfull_fold:",
            "jmp .Lwrite_start",
            ".Lwrite_start:",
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
        loop_reg = ep._reg_idx(False, "rbx")
    elif target == "arm64":
        # 257 * 4080 + 224 = 1048784 (each immediate <= 4095 and 16-byte aligned).
        # READ_LIM_ELF = 1048525 = 16 * 65533 - 3.
        lines = ["sub sp, sp, #4080"] * 257 + [
            "sub sp, sp, #224",
            "mov x19, #0",
            ".Lwant_loop:",
            f"cmp x19, #{WANT_LEN}",
            "b.eq .Lwant_done",
            "mov x8, #63",
            "mov x0, #0",
            f"add x1, sp, #{WANT_OFF}",
            "add x1, x1, x19",
            f"mov x2, #{WANT_LEN}",
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lshort",
            f"cmp x0, #{WANT_LEN}",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lwant_loop",
            ".Lshort:",
            "add x0, sp, #0",
            f"bl {short_sym}",
            ".Lshort_fold:",
            "b .Lwrite_start",
            ".Lwant_done:",
            f"add x0, sp, #{COPY_OFF}",
            f"add x1, sp, #{WANT_OFF}",
            f"bl {copy_sym}",
            "mov x19, #0",
            ".Lelf_loop:",
            "mov x8, #63",
            "mov x0, #0",
            f"add x1, sp, #{ELF_OFF}",
            "add x1, x1, x19",
            "mov x9, #65533",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "sub x9, x9, #3",
            "sub x2, x9, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lelf_done",
            "mov x9, #65533",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "sub x9, x9, #3",
            "cmp x0, x9",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lelf_loop",
            ".Lelf_done:",
            "mov x9, #65533",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "add x9, x9, x9",
            "sub x9, x9, #3",
            "cmp x19, x9",
            "b.hs .Lio_err",
            f"add x0, sp, #{HDR_OFF}",
            f"add x1, sp, #{ELF_OFF}",
            "mov x2, x19",
            f"add x3, sp, #{COPY_OFF}",
            f"bl {eg_sym}",
            f"add x0, sp, #{DIG_OFF}",
            f"add x1, sp, #{ELF_OFF}",
            "mov x2, x19",
            f"add x3, sp, #{HDR_OFF}",
            f"bl {b3_sym}",
            "add x0, sp, #0",
            f"add x1, sp, #{HDR_OFF}",
            f"add x2, sp, #{DIG_OFF}",
            f"add x3, sp, #{COPY_OFF}",
            f"bl {bv_sym}",
            ".Lfull_fold:",
            "b .Lwrite_start",
            ".Lwrite_start:",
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
        loop_reg = ep._reg_idx(True, "x19")
    else:
        raise ValueError(f"bad target `{target}`")

    want_pc = where[".Lwant_loop"]
    elf_pc = where[".Lelf_loop"]
    write_pc = where[".Lwrite_loop"]
    short_fold_pc = where[".Lshort_fold"]
    full_fold_pc = where[".Lfull_fold"]

    places_by_pc = {
        want_pc: {
            "pc": want_pc,
            "nvars": 3,
            "sp_off": -FRAME,
            "failed": False,
            "stdin_eof": False,
            "keep": [ep.RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [
                ep.r_sub(ep.r_const(WANT_LEN), ep.r_var(2)),
                ep.r_sub(ep.r_var(1), ep.r_var(2)),
            ],
            "stdin_pos": ep.r_var(2),
            "stdout_run": None,
            "spans": [("stdinSlice", -FRAME + WANT_OFF, ep.r_const(0), ep.r_var(2))],
            "decreases": ep.r_sub(ep.r_const(WANT_LEN), ep.r_var(2)),
        },
        elf_pc: {
            "pc": elf_pc,
            "nvars": 3,
            "sp_off": -FRAME,
            "failed": False,
            "stdin_eof": False,
            "keep": [ep.RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [
                ep.r_sub(ep.r_var(1), ep.r_add(ep.r_const(WANT_LEN), ep.r_var(2))),
            ],
            "stdin_pos": ep.r_add(ep.r_const(WANT_LEN), ep.r_var(2)),
            "stdout_run": None,
            "spans": [
                ("specBytes", -FRAME + COPY_OFF, WANT_LEN, WANT_SLICE_SEXPR),
                ("stdinSlice", -FRAME + ELF_OFF, ep.r_const(WANT_LEN), ep.r_var(2)),
            ],
            "decreases": ep.r_sub(ep.r_var(1), ep.r_add(ep.r_const(WANT_LEN), ep.r_var(2))),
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
            "spans": [("specBytes", -FRAME + OUT_OFF, OUT_LEN, OUT_SEXPR)],
            "decreases": ep.r_sub(ep.r_const(OUT_LEN), ep.r_var(2)),
        },
    }
    directives_by_pc = {
        short_fold_pc: ("fold", -FRAME + OUT_OFF, VERDICT, True, False, OUT_SEXPR, None),
        full_fold_pc: ("fold", -FRAME + OUT_OFF, VERDICT, False, False, OUT_SEXPR, None),
    }
    return o_bytes, places_by_pc, directives_by_pc


def build_runner(target, copy_obj, short_obj):
    """Bob's part. It requires functions that keep Carol's three orders."""
    return ep.part(target, ORDER.read_bytes(), NEEDS, [copy_obj, short_obj],
                   *build_gate_start(target, *NEEDS, ep.symbol_of(copy_obj), ep.symbol_of(short_obj)))


if __name__ == "__main__":
    target, out, *own = sys.argv[1:]
    print(ode_audit.format_audit_report(ode_audit.publish(out, build_runner(target, *(Path(f).read_bytes() for f in own)), requires=NEEDS)))
