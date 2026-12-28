#!/usr/bin/env python3
"""Proof-carrying Linux `_start` runner and one-command builder for the `examples/b3stdin` BLAKE3 CLI.

Kept under `examples/b3stdin/` so `./ode` stays domain-neutral.

Usage:
    python3 examples/b3stdin/build_b3stdin.py build-runner --target x86-64 --contract ID --requires ID... --out runner.o
    python3 examples/b3stdin/build_b3stdin.py build-exec --preset b3stdin-stream --target x86-64 --out /tmp/b3stdin
"""
import argparse
import json
import os
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
for _d in ("lang", "proof-core", "kcheck", "core", "arm64"):
    _p = str(ROOT / _d)
    if _p not in sys.path:
        sys.path.insert(0, _p)

import ode_audit
import ode_canon
import ode_exec_prove as ep
import ode_link
from delivered import contract_of
from ode_exec_prove import (
    RSP, _reg_idx, arm64_asm, proved, r_add, r_const, r_scale, r_sub, r_var, symbol_of, x86_asm,
)
from ode_tool import _library, _norm_target, _report

PROGRAMS = {
    ('x86-64', False): '6jikghoc5w3vudhi4ql7ommryg7erni6lhwhs7nvz42tqpixgbmq',
    ('arm64', False): 'kca6xgtzo7yfa5swjjuckuzl645fuzi6bxgys2nxlpsdi7zofrca',
    ('x86-64', True): '7m4egpc2cntg6cyonbcbyjdjgau4edvg7ac6v3q6tmnl3i454upq',
    ('arm64', True): 'kxhefryhhgrs4opph2enno34tmajzm7wcu3rbagzzi7xefiw7pka',
}
# Definitions in these texts: the line that the program writes, the hash of its input, and, for input of any
# length, the state after so many whole blocks.
_LINE_1K, _HASH_1K = "f7", "f10"
_LINE_ST, _HASH_ST, _STATE_ST = "f15", "f27", "f23"

def build_b3stdin_start(target, b3_sym="blake3_one_chunk", hex_sym="hex64_nl"):
    """Assemble Bob's standalone zero-libc Linux `_start` for `b3stdin` (<= 1024 B Slice 1).

    Returns `(start_o_bytes, places_by_pc)`.
    """
    out_sexpr = f"(call {_LINE_1K} (call bytes_of (call {_HASH_1K} (name stdin))))"
    if target == "x86-64":
        lines = [
            "sub rsp, 1152",
            "mov rbx, 0",
            ".Lread_loop:",
            "mov rax, 0",
            "mov rdi, 0",
            "mov rsi, rsp",
            "add rsi, rbx",
            "mov rdx, 1025",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 0",
            "je .Lread_done",
            "cmp rax, 1025",
            "ja .Lio_err",
            "add rbx, rax",
            "jmp .Lread_loop",
            ".Lread_done:",
            "lea rdi, [rsp + 1040]",
            "mov rsi, rsp",
            "mov rdx, rbx",
            f"call {b3_sym}",
            "lea rdi, [rsp + 1072]",
            "lea rsi, [rsp + 1040]",
            f"call {hex_sym}",
            "mov rbx, 0",
            ".Lwrite_loop:",
            "cmp rbx, 65",
            "je .Lwrite_done",
            "mov rax, 1",
            "mov rdi, 1",
            "lea rsi, [rsp + 1072]",
            "add rsi, rbx",
            "mov rdx, 65",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 65",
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
        read_pc = where[".Lread_loop"]
        write_pc = where[".Lwrite_loop"]
        loop_reg = _reg_idx(False, "rbx")
    elif target == "arm64":
        lines = [
            "sub sp, sp, #1152",
            "mov x19, #0",
            ".Lread_loop:",
            "mov x8, #63",
            "mov x0, #0",
            "add x1, sp, #0",
            "add x1, x1, x19",
            "mov x2, #1025",
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lread_done",
            "cmp x0, #1025",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "b .Lread_loop",
            ".Lread_done:",
            "add x0, sp, #1040",
            "add x1, sp, #0",
            "mov x2, x19",
            f"bl {b3_sym}",
            "add x0, sp, #1072",
            "add x1, sp, #1040",
            f"bl {hex_sym}",
            "mov x19, #0",
            ".Lwrite_loop:",
            "cmp x19, #65",
            "b.eq .Lwrite_done",
            "mov x8, #64",
            "mov x0, #1",
            "add x1, sp, #1072",
            "add x1, x1, x19",
            "mov x2, #65",
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #65",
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
        o_bytes = arm64_asm.build_elf("_start", "_start", lines, [], where=where)
        read_pc = where[".Lread_loop"]
        write_pc = where[".Lwrite_loop"]
        loop_reg = _reg_idx(True, "x19")
    else:
        raise ValueError(f"unknown target `{target}`")

    places_by_pc = {
        read_pc: {
            "pc": read_pc,
            "nvars": 3,
            "sp_off": -1152,
            "failed": False,
            "stdin_eof": False,
            "keep": [RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [r_sub(r_var(1), r_var(2))],
            "stdin_pos": r_var(2),
            "stdout_run": None,
            "spans": [("stdinSlice", -1152, r_const(0), r_var(2))],
            "decreases": r_sub(r_var(1), r_var(2)),
        },
        write_pc: {
            "pc": write_pc,
            "nvars": 3,
            "sp_off": -1152,
            "failed": False,
            "stdin_eof": True,
            "keep": [RSP],
            "loop_vars": [(loop_reg, 2)],
            "facts": [r_sub(r_const(65), r_var(2))],
            "stdin_pos": r_var(1),
            "stdout_run": (out_sexpr, 65, r_var(2)),
            "spans": [("specBytes", -80, 65, out_sexpr)],
            "decreases": r_sub(r_const(65), r_var(2)),
        },
    }
    return o_bytes, places_by_pc


# ---------------------------------------------------------------------------
# Bob's Streaming Static Linux `b3stdin` `_start` Builder (<= 2^64 - 1 B = 16 EB)
# ---------------------------------------------------------------------------

STREAM_B3_SYMS = (
    "b3_init",
    "b3_copy_st",
    "b3_compute_carried_cv",
    "b3_store_cv",
    "b3_finalize",
)


def build_b3stdin_stream_start(target, syms=None, hex_sym="hex64_nl"):
    """Assemble Bob's standalone zero-libc streaming Linux `_start` for `b3stdin`
    (arbitrary finite `stdin.len <= 2^64 - 1` B = 16 exabytes in a constant 5,152 B stack frame).

    Returns `(start_o_bytes, places_by_pc, directives_by_pc)`.
    """
    sm = dict(zip(STREAM_B3_SYMS, STREAM_B3_SYMS))
    if syms:
        sm.update(syms)
    out_sexpr = f"(call {_LINE_ST} (call bytes_of (call {_HASH_ST} (name stdin))))"
    if target == "x86-64":
        lines = [
            "sub rsp, 5152",
            "lea rdi, [rsp + 32]",
            f"call {sm['b3_init']}",
            ".Lafter_init:",
            "mov r12, 0",
            "mov rbx, 0",
            ".Lread_loop:",
            "mov rax, 0",
            "mov rdi, 0",
            "lea rsi, [rsp + 3488]",
            "add rsi, rbx",
            "mov rdx, 1025",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 0",
            "je .Lread_done",
            "cmp rax, 1025",
            "ja .Lio_err",
            "add rbx, rax",
            "cmp rbx, 1025",
            "je .Lflush_chunk",
            "jmp .Lread_loop",
            ".Lflush_chunk:",
            "lea rdi, [rsp + 1760]",
            "lea rsi, [rsp + 32]",
            f"call {sm['b3_copy_st']}",
            "mov rdi, rsp",
            "lea rsi, [rsp + 32]",
            "lea rdx, [rsp + 3488]",
            "mov rcx, r12",
            f"call {sm['b3_compute_carried_cv']}",
            "lea rdi, [rsp + 32]",
            "lea rsi, [rsp + 1760]",
            "mov rdx, rsp",
            "mov rcx, r12",
            f"call {sm['b3_store_cv']}",
            "movzx eax, byte ptr [rsp + 4512]",
            "mov byte ptr [rsp + 3488], al",
            "add r12, 1",
            "mov rbx, 1",
            ".Lfold_flush:",
            "jmp .Lread_loop",
            ".Lread_done:",
            "lea rdi, [rsp + 4544]",
            "lea rsi, [rsp + 32]",
            "lea rdx, [rsp + 3488]",
            "mov rcx, rbx",
            "mov r8, r12",
            f"call {sm['b3_finalize']}",
            ".Lafter_fin:",
            "lea rdi, [rsp + 4576]",
            "lea rsi, [rsp + 4544]",
            f"call {hex_sym}",
            "mov rbx, 0",
            ".Lwrite_loop:",
            "cmp rbx, 65",
            "je .Lwrite_done",
            "mov rax, 1",
            "mov rdi, 1",
            "lea rsi, [rsp + 4576]",
            "add rsi, rbx",
            "mov rdx, 65",
            "sub rdx, rbx",
            "syscall",
            "cmp rax, 65",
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
        n_reg = _reg_idx(False, "r12")
        got_reg = _reg_idx(False, "rbx")
    elif target == "arm64":
        lines = [
            "sub sp, sp, #2576",
            "sub sp, sp, #2576",
            "add x0, sp, #32",
            f"bl {sm['b3_init']}",
            ".Lafter_init:",
            "mov x20, #0",
            "mov x19, #0",
            ".Lread_loop:",
            "mov x8, #63",
            "mov x0, #0",
            "add x1, sp, #3488",
            "add x1, x1, x19",
            "mov x2, #1025",
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #0",
            "b.eq .Lread_done",
            "cmp x0, #1025",
            "b.hi .Lio_err",
            "add x19, x19, x0",
            "cmp x19, #1025",
            "b.eq .Lflush_chunk",
            "b .Lread_loop",
            ".Lflush_chunk:",
            "add x0, sp, #1760",
            "add x1, sp, #32",
            f"bl {sm['b3_copy_st']}",
            "add x0, sp, #0",
            "add x1, sp, #32",
            "add x2, sp, #3488",
            "mov x3, x20",
            f"bl {sm['b3_compute_carried_cv']}",
            "add x0, sp, #32",
            "add x1, sp, #1760",
            "add x2, sp, #0",
            "mov x3, x20",
            f"bl {sm['b3_store_cv']}",
            "add x1, sp, #3488",
            "ldrb w9, [x1, #1024]",
            "strb w9, [x1, #0]",
            "add x20, x20, #1",
            "mov x19, #1",
            ".Lfold_flush:",
            "b .Lread_loop",
            ".Lread_done:",
            "add x0, sp, #3488",
            "add x0, x0, #1056",
            "add x1, sp, #32",
            "add x2, sp, #3488",
            "mov x3, x19",
            "mov x4, x20",
            f"bl {sm['b3_finalize']}",
            ".Lafter_fin:",
            "add x0, sp, #3488",
            "add x0, x0, #1088",
            "add x1, sp, #3488",
            "add x1, x1, #1056",
            f"bl {hex_sym}",
            "mov x19, #0",
            ".Lwrite_loop:",
            "cmp x19, #65",
            "b.eq .Lwrite_done",
            "mov x8, #64",
            "mov x0, #1",
            "add x1, sp, #3488",
            "add x1, x1, #1088",
            "add x1, x1, x19",
            "mov x2, #65",
            "sub x2, x2, x19",
            "svc #0",
            "cmp x0, #65",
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
        o_bytes = arm64_asm.build_elf("_start", "_start", lines, [], where=where)
        n_reg = _reg_idx(True, "x20")
        got_reg = _reg_idx(True, "x19")
    else:
        raise ValueError(f"unknown target `{target}`")

    read_pc = where[".Lread_loop"]
    write_pc = where[".Lwrite_loop"]
    pos_row = r_add(r_scale(1024, r_var(2)), r_var(3))
    places_by_pc = {
        read_pc: {
            "pc": read_pc,
            "nvars": 4,
            "sp_off": -5152,
            "failed": False,
            "stdin_eof": False,
            "keep": [RSP],
            "loop_vars": [(n_reg, 2), (got_reg, 3)],
            "facts": [
                r_sub(r_const(1024), r_var(3)),
                r_sub(r_var(1), pos_row),
                r_sub(r_scale(1 << 54, r_var(3)), r_var(2)),
            ],
            "stdin_pos": pos_row,
            "stdout_run": None,
            "spans": [
                ("specBytes", -5120, 1728, f"(call {_STATE_ST} (name stdin) (name _v2))"),
                ("stdinSlice", -1664, r_scale(1024, r_var(2)), r_var(3)),
            ],
            "decreases": r_sub(r_var(1), pos_row),
        },
        write_pc: {
            "pc": write_pc,
            "nvars": 3,
            "sp_off": -5152,
            "failed": False,
            "stdin_eof": True,
            "keep": [RSP],
            "loop_vars": [(got_reg, 2)],
            "facts": [r_sub(r_const(65), r_var(2))],
            "stdin_pos": r_var(1),
            "stdout_run": (out_sexpr, 65, r_var(2)),
            "spans": [("specBytes", -576, 65, out_sexpr)],
            "decreases": r_sub(r_const(65), r_var(2)),
        },
    }
    directives_by_pc = {
        where[".Lafter_init"]: (
            "fold", -5120, _STATE_ST, True, False,
            f"(call {_STATE_ST} (name stdin) (num 0))", None,
        ),
        where[".Lfold_flush"]: (
            "fold", -5120, _STATE_ST, False, False,
            f"(call {_STATE_ST} (name stdin) (bin + (name _v2) (num 1)))", None,
        ),
        where[".Lafter_fin"]: (
            "split_fold",
            r_sub(r_var(2), r_const(1)),
            (
                "fold", -608, _HASH_ST, False, True,
                f"(call bytes_of (call {_HASH_ST} (name stdin)))", r_var(2),
            ),
            (
                "fold", -608, _HASH_ST, True, True,
                f"(call bytes_of (call {_HASH_ST} (name stdin)))", None,
            ),
        ),
    }
    return o_bytes, places_by_pc, directives_by_pc


# Bob's imports. The preset chooses call targets by contract, not by a
# supplier's function names, source filenames or order of delivery.
_ONE = {
    'x86-64': 'utlksb3yp4vrijxvxy3ypc3liqsupl4lrdfv3v3o6xxavgwk2lmq',
    'arm64': 'bld5xujkc6k46q7r3qdrjbuvjlxfddzrg3rml74tuxjmcugmhbma',
}
_STREAM = {
    'b3_init': 'lufcnxyx5lhqdifzl3z4f34ytzewk233leiftmg4fsyqduri3dfq',
    'b3_copy_st': 'ooxzd23jrsb6yos4eej6eikosd7nae2uo4i22toivfuyhvlcl5ua',
    'b3_store_cv': '43tozzpuf5jt2saeiyke5bf6a4qyehlbwb3vwhddmojnocnhdxlq',
}
_CARRY = {
    'x86-64': 'ib5cwjtqgehjysoqsl6ablhkr4gpgxp5mtgns5dcawmwhewxqmnq',
    'arm64': 'q6c6b43ieevinlzeiby3buqpmc2eqzfvdqqx7mu3y4ol4hialh6q',
}
_FINAL = {
    'x86-64': 'n7xgjtxtj3x5ob5fxutuzfmxuuqru7e4my3wfn4rnmdy7jeijydq',
    'arm64': 'qou5kigewscuxmfakvgqghczndc4ctddzxvof4bonsj3dodwq45q',
}


def runner(target, needs, order, stream, hex_obj):
    """Bob's half only, from the contracts: `_start`, which calls his own hex encoder and the functions of the library."""
    if (cid := ode_canon.contract_id(order)) != PROGRAMS[target, stream]:
        raise ValueError(f'this preset makes a program for the contract {PROGRAMS[target, stream]}, and not for {cid}')
    if stream:
        roles = dict(_STREAM, b3_compute_carried_cv=_CARRY[target], b3_finalize=_FINAL[target])
    else:
        roles = {'blake3_one_chunk': _ONE[target]}
    calls = {role:ode_canon.accord_symbol(cid) for role,cid in roles.items()}
    if set(calls.values()) != set(needs):
        raise ValueError('selected library contracts differ from this runner’s imports')
    formatter = symbol_of(hex_obj)
    made = build_b3stdin_stream_start(target, calls, formatter) if stream else build_b3stdin_start(target, calls['blake3_one_chunk'], formatter)
    return proved(target, order, dict(needs) | {formatter: contract_of(hex_obj)}, *made)

def main(argv=None):
    ap = argparse.ArgumentParser(prog="build_b3stdin.py", description="Build proof-carrying b3stdin runner or executable.")
    sub = ap.add_subparsers(dest="cmd", required=True)
    p_bex = sub.add_parser("build-exec", help="build, link and verify a standalone static Linux b3stdin executable")
    p_bex.add_argument("--impl", choices=("primary", "alt"), default="primary", help="BLAKE3 implementation")
    p_run = sub.add_parser("build-runner", help="prove Bob's b3stdin runner from contracts alone")
    for p in (p_bex, p_run):
        p.add_argument("--preset", choices=("b3stdin-stream", "b3stdin-1k"), default="b3stdin-stream")
        p.add_argument("--target", default="x86-64", help="Linux target: x86-64 or arm64")
        p.add_argument("--store", "-S", action="append", default=[], help="contract/module search directory")
    p_run.add_argument("--contract", required=True, metavar="ID", help="contract ID of the program")
    p_run.add_argument("--requires", nargs="+", required=True, metavar="ID", help="required library contract IDs")
    for p in (p_bex, p_run):
        p.add_argument("--out", required=True, help="output object or Linux executable")
        p.add_argument("--verifier", choices=("odeverify", "verify2", "both"), default="both")
        p.add_argument("--json", action="store_true", help="emit machine-readable JSON output")
    args = ap.parse_args(argv)
    target = _norm_target(args.target, "exec")
    arch = _norm_target(target)
    stream = args.preset == "b3stdin-stream"
    suffix = "_stream" if stream else ""
    stores = [str(ROOT / "std"), *args.store]
    texts = lambda ids: ode_canon.contracts_by_id(ids, [".", *args.store])
    if args.cmd == "build-exec":
        needs = ode_link.orders(HERE / "orders" / ("stream" if stream else "1k") / arch)
        order, = ode_canon.contracts_by_id([PROGRAMS[target, stream]], [HERE]).values()
    else:
        needs = texts(args.requires)
        order, = texts([args.contract]).values()
    with tempfile.TemporaryDirectory() as tmp:
        formatter = Path(tmp) / "hex.o"
        r = ode_audit.pack_verified(
            str(HERE / "bob_hex.ode"), str(formatter), fn_name="hex64_nl",
            target=arch, stores=stores, verifier=args.verifier,
        )
        if r["verdict"] != "shown":
            raise ValueError("; ".join(r["errors"]))
        parts = [formatter.read_bytes()]
        parts.insert(0, runner(target, needs, order, stream, parts[0]).bytes())
    if args.cmd == "build-exec":
        alt = "_alt" if args.impl == "alt" else ""
        parts += _library(
            str(HERE / f"alice_blake3{suffix}{alt}.ode"), target,
            [n.removeprefix("accord_") for n in needs], stores, args.verifier,
        )
        needs = {}
    return _report(args, ode_link.join(parts, args.out, requires=needs, verifier=args.verifier))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, FileNotFoundError) as exc:
        print(f"build_b3stdin: {exc}", file=sys.stderr)
        sys.exit(2)
