#!/usr/bin/env python3
"""High-Level Ode Phase 3: Spec-Fact Extraction, Loop `place` Helpers & Post-Lowering Invariants."""
from hl_ast import (
    Num, Var, IndexLoad, BinOp, Cmp, BoolOp, NotOp,
    X86_CALLER_POOL, X86_CALLEE_SAVED, X86_SCRATCH, ARM_ARGS, ARM_CALLER_POOL, ARM_CALLEE_SAVED, ARM_SCRATCH,
)

def _negate_cond(c):
    if isinstance(c, NotOp):
        return c.expr
    if isinstance(c, Cmp):
        inv = {"==": "!=", "!=": "==", "<": ">=", "<=": ">", ">": "<=", ">=": "<"}[c.op]
        return Cmp(inv, c.left, c.right, c.line)
    if isinstance(c, BoolOp):
        if c.op == "&&":
            return BoolOp("||", _negate_cond(c.left), _negate_cond(c.right), c.line)
        return BoolOp("&&", _negate_cond(c.left), _negate_cond(c.right), c.line)
    return NotOp(c, getattr(c, "line", 0))


def _extract_conjuncts(c):
    if isinstance(c, BoolOp) and c.op == "&&":
        return _extract_conjuncts(c.left) + _extract_conjuncts(c.right)
    if isinstance(c, NotOp):
        return _extract_conjuncts(_negate_cond(c.expr))
    if isinstance(c, Cmp):
        return [c]
    return []



def _pure_to_spec(e, bytes_params=()):
    """Convert a pure scalar expression (linear ops, power-of-two bitops, read-only `buf[idx]`/`.u32`/`.u64`) to `(spec_str, vars_used)`, or None."""
    if isinstance(e, Num):
        return str(e.val), set()
    if isinstance(e, Var):
        return e.name, {e.name}
    if isinstance(e, IndexLoad) and e.buf in bytes_params:
        if e.width == "u8":
            sub = _pure_to_spec(e.idx, bytes_params)
            if sub is not None:
                return f"{e.buf}[{sub[0]}]", ({e.buf} | sub[1])
            return None
        if e.width in ("u32", "u64"):
            nbytes = 4 if e.width == "u32" else 8
            if isinstance(e.idx, Num):
                k = e.idx.val
                terms = [
                    f"{e.buf}[{k}]" if j == 0 else f"{1 << (8 * j)} * {e.buf}[{k + j}]"
                    for j in range(nbytes)
                ]
                return "(" + " + ".join(terms) + ")", {e.buf}
            sub = _pure_to_spec(e.idx, bytes_params)
            if sub is not None:
                base_s, base_v = sub
                terms = [
                    f"{e.buf}[{base_s}]" if j == 0 else f"{1 << (8 * j)} * {e.buf}[({base_s}) + {j}]"
                    for j in range(nbytes)
                ]
                return "(" + " + ".join(terms) + ")", ({e.buf} | base_v)
            return None
    if isinstance(e, BinOp):
        if e.op in ("+", "-", "*"):
            l = _pure_to_spec(e.left, bytes_params)
            r = _pure_to_spec(e.right, bytes_params)
            if l is None or r is None:
                return None
            if e.op == "*" and not (isinstance(e.left, Num) or isinstance(e.right, Num)):
                return None
            return f"({l[0]} {e.op} {r[0]})", (l[1] | r[1])
        if e.op == "&" and isinstance(e.right, Num) and e.right.val > 0 and ((e.right.val + 1) & e.right.val) == 0:
            l = _pure_to_spec(e.left, bytes_params)
            if l is not None:
                return f"({l[0]} % {e.right.val + 1})", l[1]
        if e.op == ">>" and isinstance(e.right, Num) and 0 <= e.right.val < 64:
            l = _pure_to_spec(e.left, bytes_params)
            if l is not None:
                return f"({l[0]} / {1 << e.right.val})", l[1]
        if e.op == "<<" and isinstance(e.right, Num) and 0 <= e.right.val < 64:
            l = _pure_to_spec(e.left, bytes_params)
            if l is not None:
                return f"({l[0]} * {1 << e.right.val})", l[1]
        if e.op in ("/", "%") and isinstance(e.right, Num) and e.right.val > 0 and (e.right.val & (e.right.val - 1)) == 0:
            l = _pure_to_spec(e.left, bytes_params)
            if l is not None:
                return f"({l[0]} {e.op} {e.right.val})", l[1]
    return None


def _linear_to_spec(e):
    return _pure_to_spec(e, ())


def _cmp_to_fact(c, bytes_params=()):
    """Convert a linear `Cmp` into `(fact_str, vars_used)` for `place` inheritance, or None."""
    if not isinstance(c, Cmp):
        return None
    if c.op == "!=":
        # Every HL `Var`/`IndexLoad` is unsigned (`>= 0`), so `x != 0` implies `1 <= x`.
        if isinstance(c.right, Num) and c.right.val == 0 and isinstance(c.left, (Var, IndexLoad)):
            l = _pure_to_spec(c.left, bytes_params)
            if l is not None:
                return f"1 <= {l[0]}", l[1]
        if isinstance(c.left, Num) and c.left.val == 0 and isinstance(c.right, (Var, IndexLoad)):
            r = _pure_to_spec(c.right, bytes_params)
            if r is not None:
                return f"1 <= {r[0]}", r[1]
        return None
    l = _pure_to_spec(c.left, bytes_params)
    r = _pure_to_spec(c.right, bytes_params)
    if l is None or r is None:
        return None
    ls, lv = l
    rs, rv = r
    vs = lv | rv
    if c.op == "==":
        return f"{ls} == {rs}", vs
    if c.op == "<=":
        return f"{ls} <= {rs}", vs
    if c.op == ">=":
        return f"{rs} <= {ls}", vs
    if c.op == "<":
        return f"{ls} + 1 <= {rs}", vs
    if c.op == ">":
        return f"{rs} + 1 <= {ls}", vs
    return None




# ---------------------------------------------------------------------------
# Post-Lowering Internal Invariant Verifier (Catches Compiler Bugs Immediately)
# ---------------------------------------------------------------------------

class HLInvariantError(AssertionError):
    """Raised when High-Level Ode lowering violates an internal compiler invariant."""


_X86_VALID_NAMED_REGS = frozenset(
    X86_CALLER_POOL + ["r11"] + X86_CALLEE_SAVED
    + [f"xmm{k}" for k in range(1, 15)]
    + [f"zmm{k}" for k in range(1, 15)]
    + [f"zmm{k}" for k in range(16, 31)]
)
_ARM_VALID_NAMED_REGS = frozenset(
    ARM_ARGS + ARM_CALLER_POOL + ARM_CALLEE_SAVED
    + [f"v{k}" for k in range(0, 8)]
    + [f"v{k}" for k in range(16, 30)]
)


def _vec_alias_key(reg):
    """Map `xmmK` and `zmmK` to the same physical vector register index `K` on x86-64."""
    if reg.startswith(("xmm", "zmm")) and reg[3:].isdigit():
        return ("vec", int(reg[3:]))
    return ("reg", reg)


def verify_lowered_invariants(lowerer, asm_lines, line_nos=()):
    """Verify structural compiler invariants on every lowered function before emitting to `odec`:
      1. Zero leaked scalar or vector scratch registers.
      2. Every allocated named register belongs to the target's non-scratch allocatable pool.
      3. Zero register or `xmmK`/`zmmK` aliasing between interfering live variables.
      4. Zero `first.frame` stack-slot overlap between pre-loop and in-loop `stack var`s.
      5. Zero adjacent duplicate `place { ... }` blocks at the exact same PC.
      6. Callee-saved register / stack-frame symmetry on every `ret` / tail-call exit.
    """
    fn_tag = f"fn `{lowerer.fn_name}` ({lowerer.arch})"

    # 1. Zero leaked scratch registers
    if lowerer._live_temps:
        raise HLInvariantError(f"{fn_tag}: leaked scalar scratch register(s): {lowerer._live_temps}")
    if lowerer._vec_scratch_held:
        raise HLInvariantError(f"{fn_tag}: leaked vector scratch register(s): {lowerer._vec_scratch_held}")

    # 2. Valid architectural named registers (never active scratch/sp/x30/callee-saved NEON/wrong ISA)
    valid_pool = _ARM_VALID_NAMED_REGS if lowerer.arch == "arm64" else _X86_VALID_NAMED_REGS
    if hasattr(lowerer, "_scratch_pool"):
        active_scratch = set(lowerer._scratch_pool())
    else:
        alloc_sc = set(getattr(lowerer, "_alloc_scratch_regs", ()))
        active_scratch = (set(ARM_SCRATCH) if lowerer.arch == "arm64" else set(X86_SCRATCH)) - alloc_sc
    for vnm, (kind, loc) in lowerer.var_loc.items():
        if kind == "reg" and (loc not in valid_pool or loc in active_scratch):
            raise HLInvariantError(
                f"{fn_tag}: variable `{vnm}` assigned invalid/scratch register `{loc}`"
            )

    # 3. Zero register or `xmmK`/`zmmK` aliasing between interfering variables
    interf = getattr(lowerer, "_interf", None) or {}
    for a, nbrs in interf.items():
        la = lowerer.var_loc.get(a)
        if not la or la[0] != "reg":
            continue
        ka = _vec_alias_key(la[1]) if lowerer.arch == "x86_64" else ("reg", la[1])
        for b in nbrs:
            lb = lowerer.var_loc.get(b)
            if not lb or lb[0] != "reg":
                continue
            kb = _vec_alias_key(lb[1]) if lowerer.arch == "x86_64" else ("reg", lb[1])
            if ka == kb:
                raise HLInvariantError(
                    f"{fn_tag}: interfering variables `{a}` ({la[1]}) and `{b}` ({lb[1]}) alias"
                )

    # 4. Zero `first.frame` loop stack-slot overlap between pre-loop and in-loop `stack var`s
    stack_interf = getattr(lowerer, "_stack_interf", None) or {}
    ty_bytes = {"u64": 8, "u8": 8, "u32x4": 16, "u32x16": 64}
    for a, nbrs in stack_interf.items():
        la = lowerer.var_loc.get(a)
        if not la or la[0] != "spill":
            continue
        sa = ty_bytes.get(lowerer.var_ty.get(a, "u64"), 8)
        oa = la[1]
        for b in nbrs:
            lb = lowerer.var_loc.get(b)
            if not lb or lb[0] != "spill":
                continue
            sb = ty_bytes.get(lowerer.var_ty.get(b, "u64"), 8)
            ob = lb[1]
            if oa < ob + sb and ob < oa + sa:
                raise HLInvariantError(
                    f"{fn_tag}: loop-crossing `stack var` `{a}` [sp+{oa}..{oa+sa}) "
                    f"overlaps `{b}` [sp+{ob}..{ob+sb}) (violates `first.frame`)"
                )

    # 5. Zero adjacent duplicate `place { ... }` blocks at the exact same PC
    in_block = None  # "place" | "check" | None
    just_closed_place = False
    for raw in asm_lines:
        s = raw.strip()
        if not s:
            continue
        if in_block is not None:
            if s == "}":
                if in_block == "place":
                    just_closed_place = True
                in_block = None
            continue
        if s == "place {":
            if just_closed_place:
                raise HLInvariantError(f"{fn_tag}: two consecutive `place {{ ... }}` blocks at the same PC")
            in_block = "place"
            continue
        if s == "check {":
            in_block = "check"
            continue
        if s.startswith("@") or s == "wrap":
            continue
        just_closed_place = False

    # 6. Callee-saved prologue / epilogue symmetry on every `ret` (and tail call)
    real_insns = []
    in_b = False
    for raw in asm_lines:
        s = raw.strip()
        if s in ("place {", "check {"):
            in_b = True; continue
        if in_b:
            if s == "}": in_b = False
            continue
        if not s or s.startswith("@") or s == "wrap":
            continue
        real_insns.append(s)

    if lowerer.arch == "x86_64":
        exp_pops = [f"pop {r}" for r in reversed(lowerer.callee_saved)]
        exp_epi = ([f"add rsp, {lowerer.frame_bytes}"] if lowerer.frame_bytes > 0 else []) + exp_pops
        if exp_epi:
            for idx, ins in enumerate(real_insns):
                if ins == "ret" or (ins.startswith("jmp ") and not ins.startswith("jmp @")):
                    # Allow optional `vzeroupper` immediately before `ret` / tail `jmp`
                    end = idx - 1 if (idx > 0 and real_insns[idx - 1] == "vzeroupper") else idx
                    got = real_insns[max(0, end - len(exp_epi)):end]
                    if got != exp_epi:
                        raise HLInvariantError(
                            f"{fn_tag}: epilogue before `{ins}` is {got}, expected {exp_epi}"
                        )
    else:
        if lowerer.frame_bytes > 0:
            exp_add = f"add sp, sp, {lowerer.frame_bytes}"
            if not real_insns or real_insns[0] != f"sub sp, sp, {lowerer.frame_bytes}":
                raise HLInvariantError(
                    f"{fn_tag}: missing arm64 prologue `sub sp, sp, {lowerer.frame_bytes}` (got {real_insns[:1]})"
                )
            for idx, ins in enumerate(real_insns):
                if ins == "ret" or (ins.startswith("b ") and not ins.startswith("b @")):
                    if idx == 0 or real_insns[idx - 1] != exp_add:
                        raise HLInvariantError(
                            f"{fn_tag}: missing arm64 epilogue `{exp_add}` before `{ins}` (got {real_insns[max(0, idx-2):idx]})"
                        )

    # 7. Every lowered function must terminate cleanly (`ret` or tail jump, never running off `.text`)
    if not real_insns:
        raise HLInvariantError(f"{fn_tag}: lowered function body is empty (missing `ret`)")
    tail_ins = real_insns[-1]
    is_term = (
        tail_ins == "ret"
        or (lowerer.arch == "x86_64" and tail_ins.startswith("jmp "))
        or (lowerer.arch == "arm64" and tail_ins.startswith("b "))
    )
    if not is_term:
        raise HLInvariantError(
            f"{fn_tag}: lowered function ends with `{tail_ins}` instead of `ret` or tail jump"
        )
