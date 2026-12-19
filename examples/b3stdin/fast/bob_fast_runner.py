#!/usr/bin/env python3
"""Bob's independent zero-libc `_start` runner builder for full-performance 128 KiB streaming `b3stdin-fast`.

Takes ONLY Carol's 6 library orders (`b3_init`, `b3_copy_state`, `b3_side64`, `b3_carry_prev`,
`b3_store128`, `b3_finish128`), Bob's own verified `bob_hex.ode` hex formatter, and Carol's executable
contract (`carol_b3stdin_fast_{x86_64,arm64}.acc`). Never sees Alice's `.ode` sources or `.o` binaries.

Every normal `read(0, buf, 131072)` syscall is 128 KiB page-aligned with zero `+1` lookahead
shift and zero `memcpy`, supporting arbitrary finite inputs up to BLAKE3's 2^64 - 1 byte limit.
"""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
for d in (ROOT / "lang", ROOT / "proof-core", ROOT / "kcheck", ROOT / "arm64", ROOT / "core", ROOT / "advice"):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import ode_audit
import ode_canon
import ode_exec
import ode_exec_prove as ep
import ode_link
import asm as x86_asm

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

OUT_SEXPR = "(call hex64_nl (call bytes_of (call b3_hash (name stdin))))"

ROLES_X86 = {
    "b3_init": "6g6khv2omhbs2vejsupqf36nngwsd3u3bmm3x7ou23vrhquqvdka",
    "b3_copy_state": "kbxfnww72tztd26ttmumxv7ry4vei6jkoq4du63cog6ltp3vsdtq",
    "b3_side64": "pns67zjprstvi4h2fz4dh5yks6gecgc3jsaqbvavf4ueon3hpuva",
    "b3_carry_prev": "3ylfi2dpjqbtjfcc7pq4tgrcv2uaftqhpatajalnpgrv32r7gawa",
    "b3_store128": "hosz6wtkklrbr7fkyjtqvd4yb5gj73c7qdwkqgx3efdqq3a6yizq",
    "b3_finish128": "f7zx6v7btfraimcvpfbh5uebazxgu7od5zk6gapsbjwruldamzga",
}

ROLES_ARM = {
    "b3_init": "6g6khv2omhbs2vejsupqf36nngwsd3u3bmm3x7ou23vrhquqvdka",
    "b3_copy_state": "kri4vacqemjtqbdtn744mwrfa57ac4wfszaekgzauy7kl2lg4lba",
    "b3_side64": "dgcqlghkvyaonyjgucnl6nn2a2byu7blbrvr7nibhc6vtsnbld7a",
    "b3_carry_prev": "xyj6vjpdyt4zgaufphkrfoxwrwwzifsignqm6s34fqbp6nd7ezcq",
    "b3_store128": "hosz6wtkklrbr7fkyjtqvd4yb5gj73c7qdwkqgx3efdqq3a6yizq",
    "b3_finish128": "zokivq3bwcshcmhleacblggwv2dsuxorh6hy5vm2bryrssvst6dq",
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
        o_bytes = x86_asm.build_elf("_start", "_start", lines, [], [], where=where)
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
        o_bytes = ep.arm64_asm.build_elf("_start", "_start", lines, [], [], where=where)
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
                ("specBytes", -FRAME + ST0_OFF, STATE_SZ, "(call b3_state128 (name stdin) (name _v2))"),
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
            "stdout_run": (OUT_SEXPR, OUT_LEN, ep.r_var(2)),
            "spans": [("specBytes", -FRAME + HEX_OFF, OUT_LEN, OUT_SEXPR)],
            "decreases": ep.r_sub(ep.r_const(OUT_LEN), ep.r_var(2)),
        },
    }
    directives_by_pc = {
        where[".Lafter_init"]: (
            "fold", -FRAME + ST0_OFF, "b3_state128", True, False,
            "(call b3_state128 (name stdin) (num 0))", None,
        ),
        where[".Lfold_flush"]: (
            "fold", -FRAME + ST0_OFF, "b3_state128", False, False,
            "(call b3_state128 (name stdin) (bin + (name _v2) (num 1)))", None,
        ),
        where[".Lafter_fin"]: (
            "split_fold",
            ep.r_sub(ep.r_var(2), ep.r_const(1)),
            (
                "fold", -FRAME + DIG_OFF, "b3_hash", False, True,
                "(call bytes_of (call b3_hash (name stdin)))", ep.r_var(2),
            ),
            (
                "fold", -FRAME + DIG_OFF, "b3_hash", True, True,
                "(call bytes_of (call b3_hash (name stdin)))", None,
            ),
        ),
    }
    return o_bytes, places_by_pc, directives_by_pc


def build_runner(target, roles, orders_dir, carol_ocl_path, hex_obj_bytes):
    """Build Bob's `runner.a` archive from Carol's orders and Bob's `bob_hex.o` (zero Alice code)."""
    all_orders = ode_link.orders(orders_dir)
    calls = {role: ode_canon.accord_symbol(cid) for role, cid in roles.items()}
    needs = {sym: all_orders[sym] for sym in calls.values()}
    order = Path(carol_ocl_path).read_bytes()
    stack, limit, rhs = ode_exec.parse_exec_contract_params(order)
    if rhs != "hex64_nl(bytes_of(b3_hash(stdin)))":
        raise ValueError(f"bad executable contract rhs: {rhs}")
    hex_order = ode_link._contract(ode_audit.parse_elf64(hex_obj_bytes))
    hex_sym = ode_canon.accord_symbol(ode_canon.blake3_b32(hex_order))
    pairs = [*needs.items(), (hex_sym, hex_order)]
    callees = ep.parse_callee_contracts_from_ocl(target, pairs, order)
    defs = ep.parse_defs_from_ocl(order, pairs)
    start_o, places, directives = build_fast_start(target, calls, hex_sym)
    evidence = ep.prove_start_elf(
        start_o, target, stack, limit, OUT_SEXPR, callees, places,
        defs=defs, directives_by_pc=directives,
    )
    start_o = ode_audit.append_elf_section(start_o, ".accord", order)
    start_o = ode_audit.append_elf_section(start_o, ode_audit.PROOF_SECTION, evidence.encode("utf-8"))
    return ode_link.archive([start_o, hex_obj_bytes]), needs


def main(argv=None):
    ap = argparse.ArgumentParser(description="Build Bob's independent b3stdin-fast runner archive.")
    ap.add_argument("--target", required=True, choices=("x86-64", "arm64"))
    ap.add_argument("--orders", required=True)
    ap.add_argument("--contract", required=True)
    ap.add_argument("--hex-obj", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--verifier", default="both", choices=("odeverify", "verify2", "both"))
    args = ap.parse_args(argv)
    roles = ROLES_X86 if args.target == "x86-64" else ROLES_ARM
    archive, needs = build_runner(args.target, roles, args.orders, args.contract, Path(args.hex_obj).read_bytes())
    order = Path(args.contract).read_bytes()
    rep = ode_link.audit(archive, needs, order, verifier=args.verifier)
    if rep["errors"] or rep["verdict"] is not None:
        print(f"REFUSED: {rep['errors']}", file=sys.stderr)
        return 1
    ode_link.publish(args.out, archive)
    print(f"CONDITIONAL runner {args.out}: target={rep['target']} requires={len(rep['requires'])} insns={rep['entry_instructions']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
