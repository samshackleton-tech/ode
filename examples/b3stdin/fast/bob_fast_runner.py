#!/usr/bin/env python3
"""Bob's part of the fast `b3stdin`: `_start` with his own `hex64_nl`.

    python3 examples/b3stdin/fast/bob_fast_runner.py x86-64 runner.o bob_hex.o

He has Carol's contract of the program and her orders for six functions, and nothing of Alice's. Each `read` asks for 128 KiB, at the start of a page, and
nothing is copied afterwards. The input may have up to 2^64 - 1 bytes, the limit of BLAKE3 itself.
"""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "lang"))

import ode_audit
import ode_canon
import ode_exec_prove as ep
import ode_link
x86_asm = ep.x86_asm

BLOCK_SZ = 131072       # 128 KiB (page-aligned read(), 4 x 32 KiB AVX-512 / 32 x 4 KiB NEON)
STATE_SZ = 1792         # 54 Merkle slots (1728 B) + delayed left/right 64 KiB pair (64 B)
OUT_LEN = 65            # 64 lowercase hex digits + '\n'

CAR_OFF = 0             # [rsp + 0 .. 32]           (32 B)
LB_OFF = 32             # [rsp + 32 .. 64]          (32 B)
RB_OFF = 64             # [rsp + 64 .. 96]          (32 B)
DIG_OFF = 96            # [rsp + 96 .. 128]         (32 B)
HEX_OFF = 128           # [rsp + 128 .. 193]        (65 B)
ST0_OFF = 256           # [rsp + 256 .. 2048]       (1,792 B, below BUF)
BUF_OFF = 2048          # [rsp + 2048 .. 133120]    (131,072 B, 64-byte aligned!)
ST1_OFF = 133120        # [rsp + 133120 .. 134912]  (1,792 B, above BUF: drops old stdinSlice!)
FRAME = 134912          # 64-byte aligned (134912 = 33 * 4080 + 272 on arm64)


def order_of(target):
    """Carol's contract of the program for this processor."""
    return HERE / f"carol_b3stdin_fast_{target.replace('-', '_')}.acc"


def names(target):
    """Three definitions in Carol's contract: the line that the program writes, the hash of its input, and the state after so many blocks of 128 KiB."""
    text = order_of(target).read_text(encoding="utf-8")
    line, hashed = re.search(r"ensures stdout == (f\d+)\(bytes_of\((f\d+)\(stdin\)\)\)", text).groups()
    return line, hashed, re.search(rf"(?s)spec fn {hashed}\(.*?\{{ f\d+\((f\d+)\(a0, 0\)", text)[1]


LINE, HASH, STATE = (dict(zip(("x86-64", "arm64"), pair)) for pair in zip(names("x86-64"), names("arm64")))
OUT_SEXPR = {t: f"(call {LINE[t]} (call bytes_of (call {HASH[t]} (name stdin))))" for t in LINE}

ROLES_X86 = {
    "b3_init": "xx4b7pp3yf7m4sw3sn4mcycnnvuhxfja3llkna5c4jbn7nwyaboq",
    "b3_copy_state": "vd6lvqg4d5pzls4g4kxuet3q5lttwpkxnkjdoxfbjmy73cpscqxa",
    "b3_side64": "3clpdzrxrcbkwdzxb6hk5tpj6bkia4pr2am2hi7pprlsugrqiy7q",
    "b3_carry_prev": "3iwxeospglqtik2dwvco3ud63jisoowyu7tvn232rvirpxdu536a",
    "b3_store128": "mzm7iiuff62tlg5y6ja4gu7mylxkqfcccibwkfi55gqyh5ouoklq",
    "b3_finish128": "56dv6qqap44427jwf3dlomhqjeoz7iuxt4cma3bg27vg5txqr7yq",
}

ROLES_ARM = {
    "b3_init": "xx4b7pp3yf7m4sw3sn4mcycnnvuhxfja3llkna5c4jbn7nwyaboq",
    "b3_copy_state": "qoqa7cei64iwqs3o54ssiapbhvjipa7vdw7kuovle5aawxzouioq",
    "b3_side64": "pv4gqb2jtbqjjoi6c53qgwkg6lyorneb6mxlxucoex5vlfzxc5dq",
    "b3_carry_prev": "3pzutrk3vs4vhzsvp4qxiwezpgivykv66napsilksmitjz262hxa",
    "b3_store128": "mzm7iiuff62tlg5y6ja4gu7mylxkqfcccibwkfi55gqyh5ouoklq",
    "b3_finish128": "7fg3fsmn6r3o7ypbl6f7hskmtwlmqv27b4h26dnoqhx4tbtgyimq",
}


def _arm_add_sp(dst, off):
    """Emit `dst = sp + off` using AArch64 12-bit add immediates (max 4080 per step)."""
    lines = [f"add {dst}, sp, #0"]
    rem = off
    while rem > 0:
        step = min(rem, 4080)
        lines.append(f"add {dst}, {dst}, #{step}")
        rem -= step
    return lines


def _arm_mov_128k(dst):
    """Load 131072 (`128 KiB`) into `dst` using only `mov` + `add` (`32768 * 4`)."""
    return [
        f"mov {dst}, #32768",
        f"add {dst}, {dst}, {dst}",
        f"add {dst}, {dst}, {dst}",
    ]


def build_fast_start(target, syms, hex_sym):
    """Assemble Bob's standalone zero-libc 128 KiB streaming Linux `_start`."""
    if target == "x86-64":
        lines = [
            f"sub rsp, {FRAME}",
            f"lea rdi, [rsp + {ST0_OFF}]",
            f"call {syms['b3_init']}",
            ".Lafter_init:",
            "mov r12, 0",
            "mov rbx, 0",
            ".Lread_loop:",
            "mov rax, 0",
            "mov rdi, 0",
            f"lea rsi, [rsp + {BUF_OFF}]",
            "add rsi, rbx",
            f"mov rdx, {BLOCK_SZ}",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 0",
            "je .Lread_done",
            f"cmp rax, {BLOCK_SZ}",
            "ja .Lio_err",
            "add rbx, rax",
            f"cmp rbx, {BLOCK_SZ}",
            "je .Lflush_block",
            "jmp .Lread_loop",
            ".Lflush_block:",
            f"lea rdi, [rsp + {CAR_OFF}]",
            f"lea rsi, [rsp + {ST0_OFF}]",
            "mov rdx, r12",
            f"call {syms['b3_carry_prev']}",
            f"lea rdi, [rsp + {LB_OFF}]",
            f"lea rsi, [rsp + {BUF_OFF}]",
            "mov rdx, r12",
            "mov rcx, 0",
            f"call {syms['b3_side64']}",
            f"lea rdi, [rsp + {RB_OFF}]",
            f"lea rsi, [rsp + {BUF_OFF}]",
            "mov rdx, r12",
            "mov rcx, 1",
            f"call {syms['b3_side64']}",
            f"lea rdi, [rsp + {ST1_OFF}]",
            f"lea rsi, [rsp + {ST0_OFF}]",
            f"lea rdx, [rsp + {CAR_OFF}]",
            f"lea rcx, [rsp + {LB_OFF}]",
            f"lea r8, [rsp + {RB_OFF}]",
            "mov r9, r12",
            f"call {syms['b3_store128']}",
            f"lea rdi, [rsp + {ST0_OFF}]",
            f"lea rsi, [rsp + {ST1_OFF}]",
            f"call {syms['b3_copy_state']}",
            "add r12, 1",
            "mov rbx, 0",
            ".Lfold_flush:",
            "jmp .Lread_loop",
            ".Lread_done:",
            f"lea rdi, [rsp + {DIG_OFF}]",
            f"lea rsi, [rsp + {ST0_OFF}]",
            f"lea rdx, [rsp + {BUF_OFF}]",
            "mov rcx, rbx",
            "mov r8, r12",
            f"call {syms['b3_finish128']}",
            ".Lafter_fin:",
            f"lea rdi, [rsp + {HEX_OFF}]",
            f"lea rsi, [rsp + {DIG_OFF}]",
            f"call {hex_sym}",
            "mov rbx, 0",
            ".Lwrite_loop:",
            f"cmp rbx, {OUT_LEN}",
            "je .Lwrite_done",
            "mov rax, 1",
            "mov rdi, 1",
            f"lea rsi, [rsp + {HEX_OFF}]",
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
        o_bytes = x86_asm.build_elf("_start", "_start", lines, [], where=where)
        n_reg = ep._reg_idx(False, "r12")
        got_reg = ep._reg_idx(False, "rbx")
    elif target == "arm64":
        lines = []
        rem = FRAME
        while rem > 0:
            step = min(rem, 4080)
            lines.append(f"sub sp, sp, #{step}")
            rem -= step
        lines += _arm_add_sp("x0", ST0_OFF)
        lines += [
            f"bl {syms['b3_init']}",
            ".Lafter_init:",
            "mov x20, #0",
            "mov x19, #0",
            ".Lread_loop:",
            "mov x8, #63",
            "mov x0, #0",
            *_arm_add_sp("x1", BUF_OFF),
            "add x1, x1, x19",
            *_arm_mov_128k("x2"),
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lread_done",
            *_arm_mov_128k("x9"),
            "cmp x0, x9",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "cmp x19, x9",
            "b.eq .Lflush_block",
            "b .Lread_loop",
            ".Lflush_block:",
            *_arm_add_sp("x0", CAR_OFF),
            *_arm_add_sp("x1", ST0_OFF),
            "mov x2, x20",
            f"bl {syms['b3_carry_prev']}",
            *_arm_add_sp("x0", LB_OFF),
            *_arm_add_sp("x1", BUF_OFF),
            "mov x2, x20",
            "mov x3, #0",
            f"bl {syms['b3_side64']}",
            *_arm_add_sp("x0", RB_OFF),
            *_arm_add_sp("x1", BUF_OFF),
            "mov x2, x20",
            "mov x3, #1",
            f"bl {syms['b3_side64']}",
            *_arm_add_sp("x0", ST1_OFF),
            *_arm_add_sp("x1", ST0_OFF),
            *_arm_add_sp("x2", CAR_OFF),
            "add x3, x2, #32",
            "add x4, x2, #64",
            "mov x5, x20",
            f"bl {syms['b3_store128']}",
            *_arm_add_sp("x0", ST0_OFF),
            *_arm_add_sp("x1", ST1_OFF),
            f"bl {syms['b3_copy_state']}",
            "add x20, x20, #1",
            "mov x19, #0",
            ".Lfold_flush:",
            "b .Lread_loop",
            ".Lread_done:",
            *_arm_add_sp("x0", DIG_OFF),
            *_arm_add_sp("x1", ST0_OFF),
            *_arm_add_sp("x2", BUF_OFF),
            "mov x3, x19",
            "mov x4, x20",
            f"bl {syms['b3_finish128']}",
            ".Lafter_fin:",
            *_arm_add_sp("x0", HEX_OFF),
            *_arm_add_sp("x1", DIG_OFF),
            f"bl {hex_sym}",
            "mov x19, #0",
            ".Lwrite_loop:",
            f"cmp x19, #{OUT_LEN}",
            "b.eq .Lwrite_done",
            "mov x8, #64",
            "mov x0, #1",
            *_arm_add_sp("x1", HEX_OFF),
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
        o_bytes = ep.arm64_asm.build_elf("_start", "_start", lines, [], where=where)
        n_reg = ep._reg_idx(True, "x20")
        got_reg = ep._reg_idx(True, "x19")
    else:
        raise ValueError(f"target `{target}` not handled")

    read_pc = where[".Lread_loop"]
    write_pc = where[".Lwrite_loop"]
    pos_row = ep.r_add(ep.r_scale(BLOCK_SZ, ep.r_var(2)), ep.r_var(3))
    places_by_pc = {
        read_pc: {
            "pc": read_pc,
            "nvars": 4,
            "sp_off": -FRAME,
            "failed": False,
            "stdin_eof": False,
            "keep": [ep.RSP],
            "loop_vars": [(n_reg, 2), (got_reg, 3)],
            "facts": [
                ep.r_sub(ep.r_const(BLOCK_SZ - 1), ep.r_var(3)),
                ep.r_sub(ep.r_var(1), pos_row),
            ],
            "stdin_pos": pos_row,
            "stdout_run": None,
            "spans": [
                ("specBytes", -FRAME + ST0_OFF, STATE_SZ, f"(call {STATE[target]} (name stdin) (name _v2))"),
                ("stdinSlice", -FRAME + BUF_OFF, ep.r_scale(BLOCK_SZ, ep.r_var(2)), ep.r_var(3)),
            ],
            "decreases": ep.r_sub(ep.r_var(1), pos_row),
        },
        write_pc: {
            "pc": write_pc,
            "nvars": 3,
            "sp_off": -FRAME,
            "failed": False,
            "stdin_eof": True,
            "keep": [ep.RSP],
            "loop_vars": [(got_reg, 2)],
            "facts": [ep.r_sub(ep.r_const(OUT_LEN), ep.r_var(2))],
            "stdin_pos": ep.r_var(1),
            "stdout_run": (OUT_SEXPR[target], OUT_LEN, ep.r_var(2)),
            "spans": [("specBytes", -FRAME + HEX_OFF, OUT_LEN, OUT_SEXPR[target])],
            "decreases": ep.r_sub(ep.r_const(OUT_LEN), ep.r_var(2)),
        },
    }
    directives_by_pc = {
        where[".Lafter_init"]: (
            "fold", -FRAME + ST0_OFF, STATE[target], True, False,
            f"(call {STATE[target]} (name stdin) (num 0))", None,
        ),
        where[".Lfold_flush"]: (
            "fold", -FRAME + ST0_OFF, STATE[target], False, False,
            f"(call {STATE[target]} (name stdin) (bin + (name _v2) (num 1)))", None,
        ),
        where[".Lafter_fin"]: (
            "split_fold",
            ep.r_sub(ep.r_var(2), ep.r_const(1)),
            (
                "fold", -FRAME + DIG_OFF, HASH[target], False, True,
                f"(call bytes_of (call {HASH[target]} (name stdin)))", ep.r_var(2),
            ),
            (
                "fold", -FRAME + DIG_OFF, HASH[target], True, True,
                f"(call bytes_of (call {HASH[target]} (name stdin)))", None,
            ),
        ),
    }
    return o_bytes, places_by_pc, directives_by_pc


def needs_of(target):
    """Her orders for the six functions, {symbol: text}."""
    return ode_link.orders(HERE / "orders" / target.replace("-", "_"))


def build_runner(target, hex_obj):
    """Bob's part. It requires functions that keep Carol's six orders."""
    calls = {role: ode_canon.accord_symbol(cid) for role, cid in (ROLES_X86 if target == "x86-64" else ROLES_ARM).items()}
    return ep.part(target, order_of(target).read_bytes(), needs_of(target), [hex_obj], *build_fast_start(target, calls, ep.symbol_of(hex_obj)))


if __name__ == "__main__":
    target, out, *own = sys.argv[1:]
    print(ode_audit.format_audit_report(ode_audit.publish(out, build_runner(target, *(Path(f).read_bytes() for f in own)), requires=needs_of(target))))
