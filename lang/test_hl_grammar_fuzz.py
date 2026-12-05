#!/usr/bin/env python3
"""Compositional Grammar + Completeness + Differential + Fault-Injection Proof Fuzzer.

Generates random, valid-by-construction multi-function High-Level Ode programs by freely
composing orthogonal language axes (types, call kinds, control flow, storage, arithmetic,
joins, loops, and calling conventions) and checks four universal oracles on both `x86_64`
and `arm64`:
  1. Completeness: zero crashes, passes `verify_lowered_invariants`, and verifies `shown`
     under BOTH Lean `odeverify` and independent `verify2.py`.
  2. Differential ground-truth: Ode's spec interpreter agrees with an independent Python
     evaluator on random inputs.
  3. Fault-injection diagnostic accuracy: controlled single-defect mutations refuse on the
     expected diagnostic category (never masking a trace leak as an overflow, never dropping
     compile-time guards, never accepting violated return bounds).
  4. Crash-freedom under malformed mutations: 60 random invalid programs produce only clean
     `HLErr` / `UnifiedErr` / `ode.Err` (zero `KeyError` / `IndexError` / `TypeError`).

Seed `s` gets pattern `s % len(PATTERNS)`, so the default run (one seed a pattern) reaches every
pattern, and a pattern added later is in it at once. Set `ODE_GRAMMAR_FUZZ_SEEDS=150` for deep bug
hunts on multi-core hosts.

The functions of an even seed are written each before those that call it, those of an odd seed each
after (the entry first); and for every seed what the compiler gives out for each function is the same
in both orders. A `writes` clause with anything after the list it names (the seed's turn of `AFTER_THE_LIST`)
is refused where it is read, and the line the refusal gives is the clause of the program. Each helper function in turn is given the name of a built-in operation the
program does not use, and what the compiler gives out is the same but for the name. An instruction
put among the statements of one function is refused as an instruction, with its line; a cast put after
the value of a `let`, and a `return` with its word taken off, are refused as what they are.
"""
import os
import random
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lang"))
sys.path.insert(0, str(ROOT / "kcheck"))
sys.path.insert(0, str(ROOT / "proof-core"))

import hl_ast
import ode
import ode_audit
import ode_tool
import ode_unified

# Axis 2 of a generated program: its entry's control flow, memory use and helper mix.
PATTERNS = (
    "for_seq_join_neq",
    "while_early_join_and_calls",
    "nested_calls_and_const_fold_join",
    "ct_select_writes_out",
    "tail_call_u16_u64_stack_dst",
    "vec_u32x4_inout_and_inline",
    "nested_while_and_unroll_join",
    "subslice_chained_spec_and_divmod",
    "private_wide_callee_and_wrap",
    "pre_loop_guarded_call_clobbered_in_loop",
    "stack_var_loop_and_join",
)
N_SEEDS = int(os.environ.get("ODE_GRAMMAR_FUZZ_SEEDS", str(len(PATTERNS))))
# What may follow the use of a definition in `writes out[.. i] = f(src)`: its place `i`, nothing, a slice.
# What a `writes` clause may NOT have after the list it names (a slice of the list, a place of it).
AFTER_THE_LIST = ("[i]", "[.. i]", "[i ..]", "[.. 999]", "[0]")
# Seeds run whatever `N_SEEDS` is, for what no seed below `len(PATTERNS)` reaches: 13 has a function whose
# `stack` is a formula of an argument, and a caller of it that says no `stack`.
ALWAYS_SEEDS = (13,)


def _dual_verify(src_text, entry_fn, target, tag):
    """Compile, prove (`odeverify`), and independently verify (`ode-verify2`)."""
    with tempfile.TemporaryDirectory(prefix=f"ode_gf_{tag}_{target}_") as td:
        src_p = Path(td) / "prog.ode"
        obj_p = Path(td) / "out.o"
        pf_p = Path(td) / "out.proof"
        src_p.write_text(src_text, encoding="utf-8")
        res = ode_audit.pack_verified(
            str(src_p),
            out_obj=str(obj_p),
            out_proof=str(pf_p),
            fn_name=entry_fn,
            target=target,
            c_abi=True,
            stores=(str(ROOT / "std"),),
            verifier="odeverify",
        )
        if res["verdict"] != "shown":
            raise AssertionError(f"[{tag}/{target}] odeverify verdict={res['verdict']}\n{src_text}")
        v2 = ode_audit.audit_binary(
            str(obj_p),
            str(pf_p),
            verifier="verify2",
        )
        if v2["verdict"] != "shown":
            raise AssertionError(f"[{tag}/{target}] verify2 disagreed: {v2}\n{src_text}")


def _lowered(src_text, entry_fn):
    """{(function, implementation): what the compiler gives out for it}: its instructions, its calling
    convention, the clauses added to its contract (`stack`, `needs`) and its error, if any."""
    parsed = ode_unified.parse_unified(src_text, src="<gf_order>", c_abi_fn=entry_fn, stores=(str(ROOT / "std"),))
    return {
        (f["name"], key): (tuple(im["lines"]), im.get("calling_text"), tuple(im["extra_clauses"]), im.get("hl_err"))
        for f in parsed["fns"] for key, im in f["impls"].items()
    }


def _word(name):
    """A pattern for `name` as a whole word."""
    return rf"(?<![A-Za-z0-9_]){re.escape(name)}(?![A-Za-z0-9_])"


def _named(text, old, new):
    """`text` with the whole word `old` made `new` (None stays None)."""
    return text if text is None else re.sub(_word(old), new, text)


def _all_named(lowered, old, new):
    """What `_lowered` gave, with the whole word `old` made `new` in every text of it."""
    return {
        (_named(f, old, new), key): (tuple(_named(l, old, new) for l in v[0]), _named(v[1], old, new),
                                     tuple(_named(c, old, new) for c in v[2]), _named(v[3], old, new))
        for (f, key), v in lowered.items()
    }


# Instructions of both machines: some the reading of a body knows by sight, some only the tables have.
INSTRUCTIONS = ("mov x9, x1", "add rax, 1", "sha256h q0, q1, v2.4s", "vpaddd xmm0, xmm1, xmm2", "ret", "fmov d0, x1", "bl somewhere")


def _with_an_instruction(src_text, seed):
    """`src_text` with one of `INSTRUCTIONS` put after one of its `let` or `var` statements (by the seed).
    Returns the line the instruction is at (from 1), the instruction, the source."""
    lines = src_text.split("\n")
    spots = [i for i, l in enumerate(lines) if re.match(r"^\s+(?:stack )?(?:let|var) \w+(?:: \w+)? := ", l)]
    at = spots[seed % len(spots)]
    ins = INSTRUCTIONS[seed % len(INSTRUCTIONS)]
    pad = re.match(r"^\s*", lines[at]).group(0)
    return at + 2, ins, "\n".join(lines[:at + 1] + [pad + ins] + lines[at + 1:])


def _with_a_cast(src_text, seed):
    """`src_text` with ` as u64` after the value of one of its one-line `let` or `var` statements (by the
    seed). Returns the line of the cast (from 1) and the source."""
    lines = src_text.split("\n")
    spots = [i for i, l in enumerate(lines)
             if re.match(r"^\s+(?:stack )?(?:let|var) \w+(?:: \w+)? := \S", l) and l.count("(") == l.count(")") and not l.rstrip().endswith(("{", ","))]
    at = spots[seed % len(spots)]
    return at + 1, "\n".join(lines[:at] + [lines[at].rstrip() + " as u64"] + lines[at + 1:])


def _with_a_value_alone(src_text, seed):
    """`src_text` with the word `return` taken off one of its one-line `return` statements whose value is no
    call and begins with a name (by the seed). Returns its line (from 1), the value, the source; None if the
    source has no such statement."""
    lines = src_text.split("\n")
    spots = [i for i, l in enumerate(lines)
             if re.match(r"^\s+return [A-Za-z_]\w*(?![\w(.\[])\s*\S", l) and l.count("(") == l.count(")") and "{" not in l and "}" not in l]
    if not spots:
        return None
    at = spots[seed % len(spots)]
    value = lines[at].strip()[len("return "):]
    return at + 1, value, "\n".join(lines[:at] + [lines[at].replace("return " + value, value)] + lines[at + 1:])


def _refusals(src_text, entry_fn):
    """What the compiler says of a source it does not lower: its error, or the errors of the implementations."""
    try:
        got = _lowered(src_text, entry_fn)
    except ode_unified.UnifiedErr as e:
        return [str(e)]
    return sorted({v[3] for v in got.values() if v[3]})


def _eval_ode_spec(src_text, fn_name, args_dict):
    """Evaluate the `returns` (or `ensures`) expression of `fn_name` using `kcheck/ode.py`."""
    parsed = ode_unified.parse_unified(src_text, src="<gf_spec>", c_abi_fn=fn_name)
    spec_txt, _ = ode_unified.extract_spec(parsed, target_key="x86_64", src="<gf_spec>")
    sp = ode.Spec(spec_txt)
    ct = sp.contracts[fn_name]
    env = {}
    out_is_u32 = False
    for pname, pkind in ct["args"]:
        val = args_dict[pname]
        if re.fullmatch(r"\d+ u32", pkind):
            val = [ode.Word(val[4 * i] | (val[4 * i + 1] << 8) | (val[4 * i + 2] << 16) | (val[4 * i + 3] << 24)) for i in range(len(val) // 4)]
        env[pname] = val
    if ct.get("returns") is not None:
        return sp.eval(ode.Numbers(), ct["returns"], env)
    if ct.get("leaves"):
        lv = ct["leaves"][0]
        res = list(sp.eval(ode.Numbers(), lv["expr"], env))
        if re.fullmatch(r"\d+ u32", dict(ct["args"]).get(lv["name"], "")):
            out_b = []
            for w in res:
                wv = w.v if hasattr(w, "v") else int(w)
                out_b.extend([wv & 255, (wv >> 8) & 255, (wv >> 16) & 255, (wv >> 24) & 255])
            return out_b
        return res
    raise AssertionError(f"No returns/ensures in {fn_name}")


# ---------------------------------------------------------------------------
# Compositional Multi-Feature Program Generator
# ---------------------------------------------------------------------------

def gen_compositional_program(seed, callers_first=None, writes_form=""):
    """Generate a random multi-function Ode program + independent Python ground-truth function.

    Returns `(ode_source, entry_fn, py_oracle, sample_inputs)`. The functions are written each after
    those that call it if `callers_first` (by default: if the seed is odd), else each before them. A
    `writes` clause has `writes_form` after the list it names (nothing, as the language has it; Oracle 6 puts
    there what is refused).
    """
    rng = random.Random(202600 + seed)
    defs = []
    helpers = []

    # Axis 1: Random bounded helper (`fn` or branching `inline fn` or straight `inline fn`)
    # using random param types (`u8`, `u32`, `u64`) and random return bounds (`u8`, `u32`, `below N`).
    h1_kind = rng.choice(["fn", "inline_branch", "inline_straight"])
    h1_pty = rng.choice(["u8", "u32", "u64"])
    h1_use_wrap = rng.choice([True, False])
    h1_k = rng.randint(1, 15)
    h1_mask = rng.choice([63, 127, 255])
    h1_lim = h1_mask + 1
    h1_ret_ty = "u8" if h1_lim <= 256 else "u32"
    h1_use_below = rng.choice([True, False]) and (h1_lim < 256)
    h1_req = "requires x <= 1000000" if h1_pty == "u64" else ""

    if h1_kind == "inline_straight":
        defs.append(f"def h1_s_{seed}(x) {{ (x + {h1_k}) % {h1_lim} }}")
        op_add = "+%" if h1_use_wrap else "+"
        below_s = f" below {h1_lim}" if h1_use_below else ""
        # Optional local `buf` inside straight `inline fn` (tests `BufStmt` hygiene!)
        use_inl_buf = rng.choice([True, False])
        if use_inl_buf:
            body_h1 = f"    buf tmp[16]\n    tmp.u64(0) := (x {op_add} {h1_k}) & {h1_mask}\n    return tmp.u64(0)"
        else:
            body_h1 = f"    return (x {op_add} {h1_k}) & {h1_mask}"
        helpers.append(
            f"inline fn h1_{seed}(x: {h1_pty}) -> {h1_ret_ty}\n"
            + (f"    {h1_req}\n" if h1_req else "")
            + f"    returns h1_s_{seed}(x){below_s}\n"
            + f"{{\n{body_h1}\n}}"
        )
        py_h1 = lambda x, k=h1_k, lim=h1_lim: (x + k) % lim
    elif h1_kind == "inline_branch":
        thresh = rng.randint(10, 80)
        defs.append(
            f"def h1_s_{seed}(x) {{ if x < {thresh} then (x + {h1_k}) % {h1_lim} else (x + {h1_k + 3}) % {h1_lim} }}"
        )
        below_s = f" below {h1_lim}" if h1_use_below else ""
        op_add = "+%" if h1_use_wrap else "+"
        helpers.append(
            f"inline fn h1_{seed}(x: {h1_pty}) -> {h1_ret_ty}\n"
            + (f"    {h1_req}\n" if h1_req else "")
            + f"    returns h1_s_{seed}(x){below_s}\n"
            + f"{{\n"
            + f"    if x < {thresh} {{ return (x {op_add} {h1_k}) & {h1_mask} }}\n"
            + f"    return (x {op_add} {h1_k + 3}) & {h1_mask}\n"
            + f"}}"
        )
        py_h1 = lambda x, th=thresh, k=h1_k, lim=h1_lim: ((x + k) % lim) if x < th else ((x + k + 3) % lim)
    else:
        thresh = rng.randint(10, 80)
        defs.append(
            f"def h1_s_{seed}(x) {{ if x < {thresh} then (x + {h1_k}) % {h1_lim} else (x + {h1_k + 5}) % {h1_lim} }}"
        )
        below_s = f" below {h1_lim}" if h1_use_below else ""
        op_add = "+%" if h1_use_wrap else "+"
        helpers.append(
            f"fn h1_{seed}(x: {h1_pty}) -> {h1_ret_ty}\n"
            + (f"    {h1_req}\n" if h1_req else "")
            + f"    returns h1_s_{seed}(x){below_s}\n"
            + f"    trace depends on x\n"
            + f"{{\n"
            + f"    if x < {thresh} {{ return (x {op_add} {h1_k}) & {h1_mask} }}\n"
            + f"    return (x {op_add} {h1_k + 5}) & {h1_mask}\n"
            + f"}}"
        )
        py_h1 = lambda x, th=thresh, k=h1_k, lim=h1_lim: ((x + k) % lim) if x < th else ((x + k + 5) % lim)

    # Axis 2: Choose an entry control-flow / memory / SIMD pattern AND helper mix!
    pattern = PATTERNS[seed % len(PATTERNS)]

    # Random second helper (used by Patterns 1-3) — either a 7..10-param private `fn` (custom `calling`),
    # a 3-way `u32` scaler `fn` (`-> u32`), or a 6-param self-recursive private `fn`!
    h2_mode = rng.choice(["many_params", "scale_u32", "self_rec6"])
    n_many = rng.choice([7, 8, 9, 10])
    uses_h2 = pattern in (
        "for_seq_join_neq",
        "while_early_join_and_calls",
        "nested_calls_and_const_fold_join",
    )
    if uses_h2:
        if h2_mode == "many_params":
            pns = [f"p{i}" for i in range(n_many)]
            pdecl = ", ".join(f"{p}: u32" if i % 2 == 0 else f"{p}: u8" for i, p in enumerate(pns))
            preq = ", ".join(f"{p} <= 1000" for i, p in enumerate(pns) if i % 2 == 0)
            psum = " + ".join(pns)
            defs.append(f"def h2_s_{seed}({', '.join(pns)}) {{ {psum} }}")
            helpers.append(
                f"fn h2_{seed}({pdecl}) -> u32\n"
                f"    requires {preq}\n"
                f"    returns h2_s_{seed}({', '.join(pns)})\n"
                f"    trace depends on {', '.join(pns)}\n"
                f"{{\n    return {psum}\n}}"
            )
        elif h2_mode == "scale_u32":
            defs.append(
                f"def h2_s_{seed}(v, w) {{\n"
                f"    if w == 1 then v\n"
                f"    else if w == 2 then (v + v) % 4294967296\n"
                f"    else (v + v + v) % 4294967296\n"
                f"}}"
            )
            helpers.append(
                f"fn h2_{seed}(v: u32, w: u64) -> u32\n"
                f"    requires 1 <= w, w <= 3\n"
                f"    returns h2_s_{seed}(v, w)\n"
                f"    trace depends on v, w\n"
                f"{{\n"
                f"    if w == 1 {{ return v }}\n"
                f"    else if w == 2 {{ return (v + v) & 4294967295 }}\n"
                f"    return (v + v + v) & 4294967295\n"
                f"}}"
            )
        else:
            defs.append(f"def nz_b_{seed}(buf, pos) {{ if buf[pos] == 0 then 0 else 1 }}")
            defs.append(
                f"def h2_s_{seed}(buf, pos, end, depth) {{\n"
                f"    if pos >= end then 1\n"
                f"    else if nz_b_{seed}(buf, pos) == 0 then 0\n"
                f"    else if depth == 0 then 1\n"
                f"    else h2_s_{seed}(buf, pos + 1, end, depth - 1)\n"
                f"}}"
            )
            helpers.append(
                f"fn nz_fn_{seed}(buf: n bytes, n: number, pos: number) -> u64\n"
                f"    requires n <= 256, pos < n\n"
                f"    returns nz_b_{seed}(buf, pos)\n"
                f"    trace depends on buf, n, pos\n"
                f"{{\n    if buf[pos] == 0 {{ return 0 }}\n    return 1\n}}"
            )
            # Two seeds in three: the function that calls itself is `h2r`, and `h2` calls it once (no tail call)
            # and says no `stack`: its `stack` is worked out from `h2r`'s formula and its own frame.
            rec_name = f"h2r_{seed}" if seed % 3 != 0 else f"h2_{seed}"
            h2_head = (
                f"(buf: n bytes, n: number, pos: number, end: number, rem: number, depth: number) -> u8\n"
                f"    requires n <= 256, end <= n, pos <= end, rem == end - pos, depth <= 3\n"
                f"    returns h2_s_{seed}(buf, pos, end, depth)\n"
            )
            helpers.append(
                f"fn {rec_name}" + h2_head
                + f"    decreases rem\n"
                f"    trace depends on buf, n, pos, end, rem, depth\n"
                f"    stack 64 + 64 * rem\n"
                f"{{\n"
                f"    if rem == 0 {{ return 1 }}\n"
                f"    let ok: u64 := nz_fn_{seed}(buf, n, pos)\n"
                f"    if ok == 0 {{ return 0 }}\n"
                f"    if depth == 0 {{ return 1 }}\n"
                f"    return {rec_name}(buf, n, pos + 1, end, rem - 1, depth - 1)\n"
                f"}}"
            )
            if rec_name != f"h2_{seed}":
                helpers.append(
                    f"fn h2_{seed}" + h2_head
                    + f"    trace depends on buf, n, pos, end, rem, depth\n"
                    f"{{\n"
                    f"    let r: u8 := {rec_name}(buf, n, pos, end, rem, depth)\n"
                    f"    return r\n"
                    f"}}"
                )

    use_stack_var = rng.choice([True, False])
    stk_kw = "stack(x86_64) var" if use_stack_var else "var"
    entry_fn = f"gf_entry_{seed}"

    if pattern == "for_seq_join_neq":
        n_lanes = rng.choice([2, 3])
        c_shift = rng.choice([1, 2])
        defs.append(
            f"def lane_val_{seed}(a, b) {{ (h1_s_{seed}(a) + h1_s_{seed}(b) + {c_shift}) % 4294967296 }}"
        )
        defs.append(
            f"def scan_{seed}(buf, k) {{\n"
            f"    if k >= {n_lanes} then 1\n"
            f"    else if (buf[k * 4] + 256 * buf[k * 4 + 1] + 65536 * buf[k * 4 + 2] + 16777216 * buf[k * 4 + 3])\n"
            f"            != lane_val_{seed}(buf[16 + k], buf[24 + k]) then 0\n"
            f"    else scan_{seed}(buf, k + 1)\n"
            f"}}"
        )
        if h2_mode == "many_params":
            p_args_spec = ", ".join(f"buf[{32 + i}]" for i in range(n_many))
            extra_spec = f"h2_s_{seed}({p_args_spec})"
            extra_stmt = f"    let extra := h2_{seed}({p_args_spec})\n"
            stk_sz = 256
        elif h2_mode == "scale_u32":
            extra_spec = f"h2_s_{seed}(buf[32], w)"
            extra_stmt = f"    let extra := h2_{seed}(buf[32], w)\n"
            stk_sz = 256
        else:
            extra_spec = f"h2_s_{seed}(buf, 32, 35, 3)"
            extra_stmt = f"    let extra := h2_{seed}(buf, n, 32, 35, 3, 3)\n"
            stk_sz = 768

        helpers.append(
            f"fn scan_fn_{seed}(buf: n bytes, n: number) -> u8\n"
            f"    requires n == 48\n"
            f"    returns scan_{seed}(buf, 0)\n"
            f"    trace depends on buf, n\n"
            f"{{\n"
            f"    let K_LIM := 4294967295\n"
            f"    for k in 0..{n_lanes}\n"
            f"        maintains scan_{seed}(buf, 0) == scan_{seed}(buf, k)\n"
            f"    {{\n"
            f"        let d: u64 := buf.u32(k * 4)\n"
            f"        let a: u64 := buf[16 + k]\n"
            f"        let b: u64 := buf[24 + k]\n"
            f"        var p1: u64 := 0\n"
            f"        if a < 128 {{ p1 := h1_{seed}(a) }} else {{ p1 := h1_{seed}(a) }}\n"
            f"        join maintains p1 == h1_s_{seed}(a), p1 <= K_LIM\n"
            f"        var p2: u64 := 0\n"
            f"        if b < 128 {{ p2 := h1_{seed}(b) }} else {{ p2 := h1_{seed}(b) }}\n"
            f"        join maintains p2 == h1_s_{seed}(b), p2 <= K_LIM\n"
            f"        let s: u64 := (p1 + p2 + {c_shift}) & 4294967295\n"
            f"        join maintains s == lane_val_{seed}(a, b), s <= K_LIM\n"
            f"        if d != s {{ return 0 }}\n"
            f"    }}\n"
            f"    return 1\n"
            f"}}"
        )

        entry_src = (
            f"fn {entry_fn}(buf: n bytes, n: number, w: u64) -> u64\n"
            f"    requires n == 48, 1 <= w, w <= 3\n"
            f"    returns scan_{seed}(buf, 0) * 1000000 + {extra_spec}\n"
            f"    trace depends on buf, n, w\n"
            f"    stack {stk_sz}\n"
            f"{{\n"
            f"    let matched := scan_fn_{seed}(buf, n)\n"
            f"{extra_stmt}"
            f"    return matched * 1000000 + extra\n"
            f"}}"
        )

        def py_oracle(args):
            b, wv = args["buf"], args["w"]
            sc = 1
            for k in range(n_lanes):
                d = b[k * 4] + 256 * b[k * 4 + 1] + 65536 * b[k * 4 + 2] + 16777216 * b[k * 4 + 3]
                lv = (py_h1(b[16 + k]) + py_h1(b[24 + k]) + c_shift) % (1 << 32)
                if d != lv:
                    sc = 0
                    break
            if h2_mode == "many_params":
                ex = sum(b[32 + i] for i in range(n_many))
            elif h2_mode == "scale_u32":
                v = b[32]
                ex = v if wv == 1 else ((v * wv) % (1 << 32))
            else:
                ex = 1
                for pos in range(32, 35):
                    if b[pos] == 0:
                        ex = 0
                        break
            return sc * 1000000 + ex

    elif pattern == "while_early_join_and_calls":
        c_step = rng.randint(1, 9)
        defs.append(
            f"def wloop_{seed}(f, r, x) {{\n"
            f"    if f == 0 then r\n"
            f"    else wloop_{seed}(f - 1, (r + h1_s_{seed}(x) + {c_step}) % 4294967296, x)\n"
            f"}}"
        )
        if h2_mode == "many_params":
            p_args_spec = ", ".join(f"buf[{i}]" for i in range(n_many))
            init_spec = f"h2_s_{seed}({p_args_spec})"
            init_stmt = f"    let init_r := h2_{seed}({p_args_spec})\n"
            stk_sz = 192
        elif h2_mode == "scale_u32":
            init_spec = f"h2_s_{seed}(buf[0], w)"
            init_stmt = f"    let init_r := h2_{seed}(buf[0], w)\n"
            stk_sz = 192
        else:
            init_spec = f"h2_s_{seed}(buf, 0, 3, 3)"
            init_stmt = f"    let init_r := h2_{seed}(buf, n, 0, 3, 3, 3)\n"
            stk_sz = 640

        entry_src = (
            f"fn {entry_fn}(buf: n bytes, n: number, fuel: u64, x: u8, w: u64) -> u64\n"
            f"    requires n == 48, fuel <= 8, 1 <= w, w <= 3\n"
            f"    returns wloop_{seed}(fuel, {init_spec}, x)\n"
            f"    trace depends on buf, n, fuel, x, w\n"
            f"    stack {stk_sz}\n"
            f"{{\n"
            f"{init_stmt}"
            f"    var f: u64 := fuel\n"
            f"    var r: u64 := init_r\n"
            f"    while f > 0\n"
            f"        maintains r <= 4294967295\n"
            f"        maintains wloop_{seed}(fuel, init_r, x) == wloop_{seed}(f, r, x)\n"
            f"        decreases f\n"
            f"    {{\n"
            f"        var tag: u64 := 0\n"
            f"        if x > 50 {{ tag := 1 }} else {{ tag := 2 }}\n"
            f"        join maintains tag <= 2\n"
            f"        let hx := h1_{seed}(x)\n"
            f"        let s: u64 := r + hx + {c_step}\n"
            f"        if s >= 4294967296 {{ r := s - 4294967296 }} else {{ r := s }}\n"
            f"        f := f - 1\n"
            f"    }}\n"
            f"    return r\n"
            f"}}"
        )

        def py_oracle(args):
            b, fv, xv, wv = args["buf"], args["fuel"], args["x"], args["w"]
            if h2_mode == "many_params":
                r = sum(b[i] for i in range(n_many))
            elif h2_mode == "scale_u32":
                v = b[0]
                r = v if wv == 1 else ((v * wv) % (1 << 32))
            else:
                r = 1
                for pos in range(0, 3):
                    if b[pos] == 0:
                        r = 0
                        break
            for _ in range(fv):
                r = (r + py_h1(xv) + c_step) % (1 << 32)
            return r

    elif pattern == "nested_calls_and_const_fold_join":
        # Pattern 3: Nested `BinOp(Call, Call)` + `stack(x86_64) var` + const-folded `let` in `join`
        c_mul = rng.choice([2, 3, 4])
        defs.append(f"def pair_mul_{seed}(x, y) {{ (h1_s_{seed}(x) + h1_s_{seed}(y)) * {c_mul} }}")
        if h2_mode == "many_params":
            p_args_spec = ", ".join(f"buf[{i}]" for i in range(n_many))
            mid_spec = f"h2_s_{seed}({p_args_spec})"
            mid_call = f"h2_{seed}({p_args_spec})"
            stk_sz = 192
        elif h2_mode == "scale_u32":
            mid_spec = f"h2_s_{seed}(a, w)"
            mid_call = f"h2_{seed}(a, w)"
            stk_sz = 192
        else:
            mid_spec = f"h2_s_{seed}(buf, 0, 3, 3)"
            mid_call = f"h2_{seed}(buf, n, 0, 3, 3, 3)"
            stk_sz = 640

        entry_src = (
            f"fn {entry_fn}(buf: n bytes, n: number, a: u32, b: u8, w: u64) -> u64\n"
            f"    requires n == 48, 1 <= w, w <= 3\n"
            f"    returns pair_mul_{seed}(buf[0], b) + {mid_spec}\n"
            f"    trace depends on buf, n, a, b, w\n"
            f"    stack {stk_sz}\n"
            f"{{\n"
            f"    let K_M := {c_mul}\n"
            f"    let K_CAP := 100000\n"
            f"    {stk_kw} saved_b: u64 := b\n"
            f"    let pair_s := h1_{seed}(buf[0]) + h1_{seed}(saved_b)\n"
            f"    var adj: u64 := 0\n"
            f"    if w == 1 {{ adj := pair_s * K_M }} else {{ adj := pair_s * K_M }}\n"
            f"    join maintains adj == pair_mul_{seed}(buf[0], b), adj <= K_CAP\n"
            f"    let mid := {mid_call}\n"
            f"    return adj + mid\n"
            f"}}"
        )

        def py_oracle(args):
            bv, av, b8, wv = args["buf"], args["a"], args["b"], args["w"]
            if h2_mode == "many_params":
                m = sum(bv[i] for i in range(n_many))
            elif h2_mode == "scale_u32":
                m = av if wv == 1 else ((av * wv) % (1 << 32))
            else:
                m = 1
                for pos in range(0, 3):
                    if bv[pos] == 0:
                        m = 0
                        break
            return (py_h1(bv[0]) + py_h1(b8)) * c_mul + m

    elif pattern == "ct_select_writes_out":
        # Pattern 4: Constant-time branchless `select` + `writes out[.. i]` + `disjoint(out, src, 1)`
        # + `inline fn` with `var` param + `trace depends on n` (ZERO trace dependence on `src`!)
        n_ct = rng.choice([8, 12, 16])
        lo_c = rng.randint(40, 70)
        hi_c = lo_c + rng.randint(20, 40)
        delta_c = rng.randint(5, 30)
        defs.append(
            f"def ct_step_{seed}(c) {{ if {lo_c} <= c && c <= {hi_c} then c + {delta_c} else c }}"
        )
        defs.append(
            f"def ct_map_{seed}(src) {{ [ct_step_{seed}(src[i]) % 256 for i in 0..{n_ct}] }}"
        )
        helpers.append(
            f"inline fn ct_apply_{seed}(c: u64, var dst: u64)\n"
            f"{{\n"
            f"    let shifted: u64 := c +% {delta_c}\n"
            f"    let m1: u64 := select(c <= {hi_c}, shifted, c)\n"
            f"    dst := select(c >= {lo_c}, m1, c)\n"
            f"    join maintains dst == ct_step_{seed}(c), dst <= 255\n"
            f"}}"
        )
        entry_src = (
            f"fn {entry_fn}(src: n bytes, out: {n_ct} bytes, n: number)\n"
            f"    requires n == {n_ct}, disjoint(src, out, 1)\n"
            f"    ensures out = ct_map_{seed}(src)\n"
            f"    trace depends on n\n"
            f"    stack 0\n"
            f"{{\n"
            f"    var i: u64 := 0\n"
            f"    while i < {n_ct}\n"
            f"        maintains i <= {n_ct}\n"
            f"        writes out[.. i] = ct_map_{seed}(src){writes_form}\n"
            f"        decreases {n_ct} - i\n"
            f"    {{\n"
            f"        var v: u64 := 0\n"
            f"        ct_apply_{seed}(src[i], v)\n"
            f"        out[i] := v\n"
            f"        i += 1\n"
            f"    }}\n"
            f"}}"
        )

        def py_oracle(args):
            s = args["src"]
            return [(s[i] + delta_c if lo_c <= s[i] <= hi_c else s[i]) for i in range(n_ct)]

    elif pattern == "tail_call_u16_u64_stack_dst":
        # Pattern 5: `buf.u16` + `buf.u64` loads + `const` param `inline fn` + `stack(x86_64) var`
        # as BOTH argument AND return destination of `h1` + direct tail call `return h2(...)`!
        k_sh = rng.choice([1, 2, 3])
        defs.append(f"def csh_{seed}(x) {{ (x + {k_sh}) % 256 }}")
        helpers.append(
            f"inline fn csh_inl_{seed}(const K: u64, x: u32) -> u8\n"
            f"    returns csh_{seed}(x)\n"
            f"{{\n"
            f"    return (x + K) & 255\n"
            f"}}"
        )
        # Tail-called wrapper helper combining u16, u64 low bits, h1(b), and csh(b)
        defs.append(
            f"def tail_comb_{seed}(u16v, u64low, h1v, csv) {{ u16v + u64low + h1v + csv }}"
        )
        helpers.append(
            f"fn tail_add_{seed}(u16v: u32, u64low: u32, h1v: u8, csv: u8) -> u64\n"
            f"    returns tail_comb_{seed}(u16v, u64low, h1v, csv)\n"
            f"    trace depends on u16v, u64low, h1v, csv\n"
            f"{{\n"
            f"    return u16v + u64low + h1v + csv\n"
            f"}}"
        )
        entry_src = (
            f"fn {entry_fn}(buf: n bytes, n: number, b: u8) -> u64\n"
            f"    requires n == 48\n"
            f"    returns tail_comb_{seed}(buf[0] + 256 * buf[1], buf[8], h1_s_{seed}(b), csh_{seed}(b))\n"
            f"    trace depends on buf, n, b\n"
            f"    stack 192\n"
            f"{{\n"
            f"    {stk_kw} saved_b: u64 := b\n"
            f"    {stk_kw} h1_dst: u64 := h1_{seed}(saved_b)\n"
            f"    let u16v: u64 := buf[0] + (buf[1] << 8)\n"
            f"    let qword: u64 := buf.u64(8)\n"
            f"    let lowb: u64 := qword & 255\n"
            f"    let csv := csh_inl_{seed}({k_sh}, saved_b)\n"
            f"    let h1_reg: u64 := h1_dst\n"
            f"    return tail_add_{seed}(u16v, lowb, h1_reg, csv)\n"
            f"}}"
        )

        def py_oracle(args):
            bv, b8 = args["buf"], args["b"]
            u16v = bv[0] + 256 * bv[1]
            lowb = bv[8]
            return u16v + lowb + py_h1(b8) + ((b8 + k_sh) % 256)

    elif pattern == "nested_while_and_unroll_join":
        # Pattern 7: Nested `while` loops exiting inner loop back to enclosing outer loop header
        # (Scope Defect #1) composed with `for k in 0..N unroll { ... join maintains ... k ... }`
        # (Scope Defect #2), verified on both x86_64 and arm64 by BOTH `odeverify` and `ode-verify2`!
        unroll_n = rng.choice([1, 2, 3])
        step_k = rng.choice([1, 2, 3])
        defs.append(f"def nest_unroll_{seed}(n, x) {{ n + x + {unroll_n * step_k} }}")
        entry_src = (
            f"fn {entry_fn}(n: u64, x: u64) -> u64\n"
            f"    requires n <= 8, x <= 255\n"
            f"    returns nest_unroll_{seed}(n, x)\n"
            f"    trace depends on n, x\n"
            f"    stack 64\n"
            f"{{\n"
            f"    var i: u64 := 0\n"
            f"    while i < n\n"
            f"        maintains i <= n\n"
            f"        decreases n - i\n"
            f"    {{\n"
            f"        var j: u64 := i\n"
            f"        while j < n\n"
            f"            maintains i <= j, j <= n\n"
            f"            decreases n - j\n"
            f"        {{\n"
            f"            j := j + 1\n"
            f"        }}\n"
            f"        i := i + 1\n"
            f"    }}\n"
            f"    var acc: u64 := i + x\n"
            f"    for k in 0..{unroll_n} unroll {{\n"
            f"        acc := acc + {step_k}\n"
            f"        join maintains acc == n + x + (k + 1) * {step_k}\n"
            f"    }}\n"
            f"    return acc\n"
            f"}}"
        )

        def py_oracle(args, u_add=unroll_n * step_k):
            return args["n"] + args["x"] + u_add

    elif pattern == "vec_u32x4_inout_and_inline":
        # Pattern 6: `u32x4` SIMD `inline fn` + `buf tmp[16]` (`frameW`) vector->scalar readback
        # + alternating separate (`out`/`a`/`b` `disjoint`) vs in-place `inout` (`h: 16 bytes` `wroteW`)!
        use_inout = rng.choice([True, False])
        use_xor = rng.choice([True, False])
        if use_inout:
            defs.append(
                f"def vec_spec_{seed}(ws) {{\n"
                f"    [ws[0] + ws[2], ws[1] + ws[3], (ws[0] + ws[2]) + ws[2], (ws[1] + ws[3]) + ws[3]]\n"
                f"}}"
            )
            entry_src = (
                f"fn {entry_fn}(h: 4 u32)\n"
                f"    ensures h = vec_spec_{seed}(h)\n"
                f"    trace depends on nothing\n"
                f"    stack 32\n"
                f"{{\n"
                f"    let h01: u64 := h.u64(0)\n"
                f"    let w0: u64 := h01 & 4294967295\n"
                f"    let w1: u64 := h01 >> 32\n"
                f"    let w2: u64 := h.u32(8)\n"
                f"    let w3: u64 := h.u32(12)\n"
                f"    let s0: u64 := (w0 +% w2) & 4294967295\n"
                f"    let s1: u64 := (w1 +% w3) & 4294967295\n"
                f"    h.u64(0) := s0 | (s1 << 32)\n"
                f"    let r0: u64 := h.u32(0)\n"
                f"    let r1: u64 := h.u32(4)\n"
                f"    let t0: u64 := (r0 +% w2) & 4294967295\n"
                f"    let t1: u64 := (r1 +% w3) & 4294967295\n"
                f"    h.u64(8) := t0 | (t1 << 32)\n"
                f"}}"
            )

            def py_oracle(args):
                hb = args["h"]
                ws = [hb[4 * i] | (hb[4 * i + 1] << 8) | (hb[4 * i + 2] << 16) | (hb[4 * i + 3] << 24) for i in range(4)]
                m32 = 0xFFFFFFFF
                o0 = (ws[0] + ws[2]) & m32
                o1 = (ws[1] + ws[3]) & m32
                o2 = (o0 + ws[2]) & m32
                o3 = (o1 + ws[3]) & m32
                out_b = []
                for wv in (o0, o1, o2, o3):
                    out_b.extend([wv & 255, (wv >> 8) & 255, (wv >> 16) & 255, (wv >> 24) & 255])
                return out_b
        else:
            op_sym = "^" if use_xor else "+"
            op_hl = "^" if use_xor else "+%"
            defs.append(
                f"def vec_spec_{seed}(a, b) {{ [a[i] {op_sym} b[i] for i in 0..4] }}"
            )
            helpers.append(
                f"inline fn vmix_{seed}(x: u32x4, y: u32x4) -> u32x4\n"
                f"{{\n"
                f"    return x {op_hl} y\n"
                f"}}"
            )
            entry_src = (
                f"fn {entry_fn}(out: 4 u32, a: 4 u32, b: 4 u32)\n"
                f"    requires disjoint(out, a, 1), disjoint(out, b, 1)\n"
                f"    ensures out = vec_spec_{seed}(a, b)\n"
                f"    trace depends on nothing\n"
                f"    stack 32\n"
                f"{{\n"
                f"    buf tmp[16]\n"
                f"    let va: u32x4 := a.u32x4(0)\n"
                f"    let vb: u32x4 := b.u32x4(0)\n"
                f"    let vc: u32x4 := vmix_{seed}(va, vb)\n"
                f"    tmp.u32x4(0) := vc\n"
                f"    let p01: u64 := tmp.u64(0)\n"
                f"    let w2: u64 := tmp.u32(8)\n"
                f"    let w3: u64 := tmp.u32(12)\n"
                f"    out.u64(0) := p01\n"
                f"    out.u64(8) := w2 | (w3 << 32)\n"
                f"}}"
            )

            def py_oracle(args):
                ab, bb = args["a"], args["b"]
                wa = [ab[4 * i] | (ab[4 * i + 1] << 8) | (ab[4 * i + 2] << 16) | (ab[4 * i + 3] << 24) for i in range(4)]
                wb = [bb[4 * i] | (bb[4 * i + 1] << 8) | (bb[4 * i + 2] << 16) | (bb[4 * i + 3] << 24) for i in range(4)]
                out_b = []
                for i in range(4):
                    wv = (wa[i] ^ wb[i]) if use_xor else ((wa[i] + wb[i]) & 0xFFFFFFFF)
                    out_b.extend([wv & 255, (wv >> 8) & 255, (wv >> 16) & 255, (wv >> 24) & 255])
                return out_b

    elif pattern == "subslice_chained_spec_and_divmod":
        # Pattern 8: Chained tail-call spec defs (`outer -> mid -> leaf`) + computed-length
        # sub-slice call (`b[off .. off + k * 4]`) + packed bitfield div/mod (`derive_divmod`)!
        th_c = rng.randint(20, 200)
        defs.append(
            f"def sub_leaf_{seed}(b, m) {{ if m < 4 then 0 else if b[0] < {th_c} then 1 else 0 }}"
        )
        defs.append(
            f"def sub_mid_{seed}(b, m) {{ sub_leaf_{seed}(b, m) }}"
        )
        defs.append(
            f"def sub_outer_{seed}(b, n, off, k, x) {{\n"
            f"    if off + k * 4 > n then 0\n"
            f"    else if sub_mid_{seed}(b[off .. off + k * 4], k * 4) == 0 then 0\n"
            f"    else (x / 16) % 4 + x % 16\n"
            f"}}"
        )
        helpers.append(
            f"fn chk_sub_{seed}(sub: m bytes, m: number) -> u64\n"
            f"    requires m <= 48\n"
            f"    returns sub_leaf_{seed}(sub, m)\n"
            f"    trace depends on sub, m\n"
            f"{{\n"
            f"    if m < 4 {{ return 0 }}\n"
            f"    if sub[0] < {th_c} {{ return 1 }}\n"
            f"    return 0\n"
            f"}}"
        )
        entry_src = (
            f"fn {entry_fn}(buf: n bytes, n: number, off: number, k: number, x: u8) -> u64\n"
            f"    requires n == 48, off <= 32, k <= 8\n"
            f"    returns sub_outer_{seed}(buf, n, off, k, x)\n"
            f"    trace depends on buf, n, off, k, x\n"
            f"    stack 128\n"
            f"{{\n"
            f"    if off + k * 4 > n {{ return 0 }}\n"
            f"    let sub := buf + off\n"
            f"    let sub_n := k * 4\n"
            f"    let ok := chk_sub_{seed}(sub, sub_n)\n"
            f"    if ok == 0 {{ return 0 }}\n"
            f"    let hi := (x >> 4) & 3\n"
            f"    let lo := x & 15\n"
            f"    return hi + lo\n"
            f"}}"
        )

        def py_oracle(args, th=th_c):
            b, n_v, off_v, k_v, x_v = args["buf"], args["n"], args["off"], args["k"], args["x"]
            if off_v + k_v * 4 > n_v:
                return 0
            sub = b[off_v : off_v + k_v * 4]
            if len(sub) < 4 or sub[0] >= th:
                return 0
            return ((x_v // 16) % 4) + (x_v % 16)

    elif pattern == "private_wide_callee_and_wrap":
        # Pattern 9: Caller holding callee-saved locals tail-calling a 9-param private helper
        # (omitting `stack` to exercise auto-stack call-slot / `x30` reservation) whose body
        # executes a wrapping `+%` after a spec `if` branch (`prove.py` `t wrap` unwind).
        d_bias = rng.randint(1, 200)
        defs.append(
            f"def wide_wrap_leaf_{seed}(a0, a1, a2, a3, a4, a5, a6, a7, d) {{\n"
            f"    if a7 != 0 then (a0 + a1 + a2 + a3 + a4 + a5 + a6) % 4294967296\n"
            f"    else if a0 + a1 < a2 + d then 1 else 0\n"
            f"}}"
        )
        helpers.append(
            f"fn wide9_wrap_{seed}(\n"
            f"    a0: u8, a1: u8, a2: u8, a3: u8, a4: u8, a5: u8, a6: u8, a7: u8, d: number\n"
            f") -> u64\n"
            f"    requires 1 <= d, d <= 1000\n"
            f"    returns wide_wrap_leaf_{seed}(a0, a1, a2, a3, a4, a5, a6, a7, d)\n"
            f"    trace depends on a0, a1, a2, a3, a4, a5, a6, a7, d\n"
            f"{{\n"
            f"    if a7 != 0 {{\n"
            f"        return (a0 + a1 + a2 + a3 + a4 + a5 + a6) & 4294967295\n"
            f"    }}\n"
            f"    let rhs: u64 := a2 +% d\n"
            f"    if a0 + a1 < rhs {{ return 1 }}\n"
            f"    return 0\n"
            f"}}"
        )
        helpers.append(
            f"fn mid_wide9_{seed}(buf: n bytes, n: number, k: number, x: u8) -> u64\n"
            f"    requires n == 48, k <= 8\n"
            f"    returns wide_wrap_leaf_{seed}(\n"
            f"        buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], x, k + {d_bias})\n"
            f"    trace depends on buf, n, k, x\n"
            f"{{\n"
            f"    let v0: u64 := buf[0]\n"
            f"    let v1: u64 := buf[1]\n"
            f"    let v2: u64 := buf[2]\n"
            f"    let v3: u64 := buf[3]\n"
            f"    let v4: u64 := buf[4]\n"
            f"    let v5: u64 := buf[5]\n"
            f"    let v6: u64 := buf[6]\n"
            f"    return wide9_wrap_{seed}(v0, v1, v2, v3, v4, v5, v6, x, k + {d_bias})\n"
            f"}}"
        )
        entry_src = (
            f"fn {entry_fn}(buf: n bytes, n: number, k: number, x: u8) -> u64\n"
            f"    requires n == 48, k <= 8\n"
            f"    returns wide_wrap_leaf_{seed}(\n"
            f"        buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], x, k + {d_bias})\n"
            f"    trace depends on buf, n, k, x\n"
            f"    stack 256\n"
            f"{{\n"
            f"    return mid_wide9_{seed}(buf, n, k, x)\n"
            f"}}"
        )

        def py_oracle(args, db=d_bias):
            b, kv, xv = args["buf"], args["k"], args["x"]
            if xv != 0:
                return sum(b[:7]) % (1 << 32)
            return 1 if (b[0] + b[1]) < (b[2] + kv + db) else 0

    elif pattern == "stack_var_loop_and_join":
        # Pattern 11: Symmetric `Place.frameVars` — pre-loop mutable `stack var`s + unchanged
        # `stack let` named directly in `maintains`/`decreases`/`check`, plus loop-body `stack var`
        # and branch-local `stack var` (`drop_slot`) crossing `join maintains`, dual-verified!
        bias = rng.choice([1, 2, 3])
        defs.append(
            f"def sv_sum_{seed}(k) {{ if k == 0 then 0 else sv_sum_{seed}(k - 1) + k + {bias} }}"
        )
        helpers.append(
            f"inline fn check_sv_{seed}(a: u64, lim: u64) -> u64\n"
            f"    requires a == sv_sum_{seed}(lim)\n"
            f"{{\n"
            f"    return a\n"
            f"}}"
        )
        entry_src = (
            f"fn {entry_fn}(n: u64) -> u64\n"
            f"    requires n <= 16\n"
            f"    returns sv_sum_{seed}(n)\n"
            f"    trace depends on n\n"
            f"    stack 96\n"
            f"{{\n"
            f"    stack var i: u64 := 0\n"
            f"    stack var acc: u64 := 0\n"
            f"    stack let lim: u64 := n\n"
            f"    while i < lim\n"
            f"        maintains i <= lim\n"
            f"        maintains acc == sv_sum_{seed}(i)\n"
            f"        maintains acc <= 32 * i\n"
            f"        decreases lim - i\n"
            f"    {{\n"
            f"        stack var step: u64 := 0\n"
            f"        if i == 0 {{\n"
            f"            stack var tmp_b: u64 := 9\n"
            f"            step := {1 + bias}\n"
            f"        }} else {{\n"
            f"            step := i + {1 + bias}\n"
            f"        }}\n"
            f"        join maintains step == i + {1 + bias}\n"
            f"        acc := acc + step\n"
            f"        i := i + 1\n"
            f"    }}\n"
            f"    return check_sv_{seed}(acc, lim)\n"
            f"}}"
        )

        def py_oracle(args, b=bias):
            nv = args["n"]
            return sum(k + b for k in range(1, nv + 1))

    else:
        # Pattern 10: Pre-loop guarded call (`let ok0 := callee0(...); if ok0 == 0 { return 0 }`)
        # in a 7-param private helper followed by a `while`/`for` loop calling a 6-param callee
        # that clobbers caller-saved registers (like `r8`), verifying `_emit_loop_place` never
        # emits `keep` or `fact` over a call-clobbered dead register.
        n_lim = rng.choice([4, 6, 8])
        c_mod = rng.choice([2, 4])
        c_mask = c_mod - 1
        use_for = rng.choice([True, False])
        defs.append(
            f"def clob_l0_{seed}(a, b, c, mode, bias) {{\n"
            f"    if (a[0] + b[0] + c[0] + mode + bias) % {c_mod} == 0 then 1 else 0\n"
            f"}}"
        )
        defs.append(
            f"def clob_lk_{seed}(a, b, c, mode, k) {{\n"
            f"    if (a[k] + b[k] + c[k] + mode) % {c_mod} == 0 then 1 else 0\n"
            f"}}"
        )
        defs.append(
            f"def clob_tail_{seed}(a, b, c, mode, k) {{\n"
            f"    if k >= {n_lim} then 1\n"
            f"    else if clob_lk_{seed}(a, b, c, mode, k) == 0 then 0\n"
            f"    else clob_tail_{seed}(a, b, c, mode, k + 1)\n"
            f"}}"
        )
        defs.append(
            f"def clob_all_{seed}(a, b, c, mode, bias) {{\n"
            f"    if clob_l0_{seed}(a, b, c, mode, bias) == 0 then 0\n"
            f"    else clob_tail_{seed}(a, b, c, mode, 1)\n"
            f"}}"
        )
        helpers.append(
            f"fn clob_f0_{seed}(\n"
            f"    a: n bytes, b: n bytes, c: n bytes, n: number,\n"
            f"    mode: number, blo: number, bhi: number\n"
            f") -> u64\n"
            f"    requires n == 16, mode < 16, blo < 16, bhi < 16\n"
            f"    returns clob_l0_{seed}(a, b, c, mode, blo + 16 * bhi) below 2\n"
            f"    trace depends on a, b, c, n, mode, blo, bhi\n"
            f"{{\n"
            f"    if ((a[0] + b[0] + c[0] + mode + blo + (bhi << 4)) & {c_mask}) == 0 {{ return 1 }}\n"
            f"    return 0\n"
            f"}}"
        )
        helpers.append(
            f"fn clob_fk_{seed}(\n"
            f"    a: n bytes, b: n bytes, c: n bytes, n: number,\n"
            f"    mode: number, k: number\n"
            f") -> u64\n"
            f"    requires n == 16, mode < 16, k < {n_lim}\n"
            f"    returns clob_lk_{seed}(a, b, c, mode, k) below 2\n"
            f"    trace depends on a, b, c, n, mode, k\n"
            f"{{\n"
            f"    let s0: u64 := a[k] + b[k]\n"
            f"    let s1: u64 := c[k] + mode\n"
            f"    if ((s0 + s1) & {c_mask}) == 0 {{ return 1 }}\n"
            f"    return 0\n"
            f"}}"
        )
        if use_for:
            loop_txt = (
                f"    for k in 1..{n_lim}\n"
                f"        maintains clob_tail_{seed}(a, b, c, mode, k) == clob_tail_{seed}(a, b, c, mode, 1)\n"
                f"    {{\n"
                f"        let ok: u64 := clob_fk_{seed}(a, b, c, 16, mode, k)\n"
                f"        if ok == 0 {{ return 0 }}\n"
                f"    }}\n"
            )
        else:
            loop_txt = (
                f"    var k: u64 := 1\n"
                f"    while k < {n_lim}\n"
                f"        maintains 1 <= k, k <= {n_lim}\n"
                f"        maintains clob_tail_{seed}(a, b, c, mode, k) == clob_tail_{seed}(a, b, c, mode, 1)\n"
                f"        decreases {n_lim} - k\n"
                f"    {{\n"
                f"        let ok: u64 := clob_fk_{seed}(a, b, c, 16, mode, k)\n"
                f"        if ok == 0 {{ return 0 }}\n"
                f"        k += 1\n"
                f"    }}\n"
            )
        helpers.append(
            f"fn clob_wide_{seed}(\n"
            f"    a: n bytes, b: n bytes, c: n bytes, n: number,\n"
            f"    mode: number, blo: number, bhi: number\n"
            f") -> u64\n"
            f"    requires n == 16, mode < 16, blo < 16, bhi < 16\n"
            f"    returns clob_all_{seed}(a, b, c, mode, blo + 16 * bhi) below 2\n"
            f"    trace depends on a, b, c, n, mode, blo, bhi\n"
            f"{{\n"
            f"    let ok0: u64 := clob_f0_{seed}(a, b, c, 16, mode, blo, bhi)\n"
            f"    if ok0 == 0 {{ return 0 }}\n"
            + loop_txt
            + f"    return 1\n"
            f"}}"
        )
        entry_src = (
            f"fn {entry_fn}(buf: n bytes, n: number, k: number, x: u8) -> u64\n"
            f"    requires n == 48, k <= 8\n"
            f"    returns clob_all_{seed}(buf[0 .. 16], buf[16 .. 32], buf[32 .. 48], k, x % 16)\n"
            f"    trace depends on buf, n, k, x\n"
            f"    stack 256\n"
            f"{{\n"
            f"    return clob_wide_{seed}(buf, buf + 16, buf + 32, 16, k, x & 15, 0)\n"
            f"}}"
        )

        def py_oracle(args, nl=n_lim, cm=c_mod):
            bv, kv, xv = args["buf"], args["k"], args["x"]
            a, b, c = bv[0:16], bv[16:32], bv[32:48]
            if (a[0] + b[0] + c[0] + kv + (xv % 16)) % cm != 0:
                return 0
            return 1 if all((a[i] + b[i] + c[i] + kv) % cm == 0 for i in range(1, nl)) else 0

    # Axis 3: the order the functions are written in (the order has no part in the random choices above).
    items = helpers + [entry_src]
    if (seed % 2 == 1) if callers_first is None else callers_first:
        items = items[::-1]
    full_src = "\n\n".join(defs + items) + "\n"

    # Concrete sample inputs matching the entry contract's `requires`
    samples = []
    for _ in range(4):
        buf_bytes = [rng.randint(0, 255) for _ in range(48)]
        b16_a = [rng.randint(0, 255) for _ in range(16)]
        b16_b = [rng.randint(0, 255) for _ in range(16)]
        b16_h = [rng.randint(0, 255) for _ in range(16)]
        ct_len = n_ct if pattern == "ct_select_writes_out" else 16
        samples.append({
            "buf": buf_bytes,
            "src": b16_a[:ct_len],
            "out": [0] * ct_len,
            "h": b16_h,
            "n": ct_len if pattern == "ct_select_writes_out" else (rng.randint(0, 6) if pattern == "nested_while_and_unroll_join" else 48),
            "fuel": rng.randint(0, 5),
            "off": rng.randint(0, 32),
            "k": rng.randint(0, 8),
            "a": b16_a if pattern == "vec_u32x4_inout_and_inline" else rng.randint(0, 500000),
            "b": b16_b if pattern == "vec_u32x4_inout_and_inline" else rng.randint(0, 255),
            "x": rng.randint(0, 255),
            "w": rng.randint(1, 3),
        })
    return full_src, entry_fn, py_oracle, samples


class TestGrammarAndFaultFuzzer(unittest.TestCase):
    def test_01_compositional_grammar_completeness_and_differential_oracle(self):
        """Generate `N_SEEDS` random multi-feature Ode programs, check Python-vs-Ode spec
        differential equality, and verify `shown` under BOTH `odeverify` and `verify2.py`
        on BOTH `x86_64` and `arm64`."""
        self.assertIn("stack 64 + 64 * rem", gen_compositional_program(13)[0])
        self.assertIn("fn h2r_13(", gen_compositional_program(13)[0])
        renames = regular_called = values_alone = writes_refused = 0
        for seed in list(range(N_SEEDS)) + [s for s in ALWAYS_SEEDS if s >= N_SEEDS]:
            src, entry_fn, py_oracle, samples = gen_compositional_program(seed)
            # Oracle 2: Differential ground-truth spec check
            for samp in samples:
                want = py_oracle(samp)
                got = _eval_ode_spec(src, entry_fn, samp)
                self.assertEqual(got, want, f"seed={seed} spec mismatch: got={got} want={want}\n{src}")
            # Oracle 5: what the compiler gives out does not depend on the order the functions are written in
            callees_first = _lowered(gen_compositional_program(seed, callers_first=False)[0], entry_fn)
            callers_first = _lowered(gen_compositional_program(seed, callers_first=True)[0], entry_fn)
            self.assertGreaterEqual(len(callees_first), 2, f"seed={seed}")       # an implementation for each target
            self.assertEqual(callers_first, callees_first, f"seed={seed}: the order of the functions shows in the code\n{src}")
            # Oracle 6: a `writes` clause with anything after the list it names is refused where it is read, and
            # the line the refusal gives is the clause this program has
            if PATTERNS[seed % len(PATTERNS)] == "ct_select_writes_out":
                more = AFTER_THE_LIST[(seed // len(PATTERNS)) % len(AFTER_THE_LIST)]
                other = gen_compositional_program(seed, writes_form=more)[0]
                clause = [(k, l.strip()) for k, l in enumerate(src.split("\n"), 1) if l.strip().startswith("writes ")]
                self.assertEqual(len(clause), 1, f"seed={seed}")
                self.assertEqual(other.split("\n")[clause[0][0] - 1].strip(), clause[0][1] + more, f"seed={seed}")
                refused = {key: err for key, (_, _, _, err) in _lowered(other, entry_fn).items() if err}
                self.assertEqual({arch for _, arch in refused}, {"x86_64", "arm64"}, f"seed={seed}\n{other}")
                self.assertEqual(set(refused.values()), {
                    f"<gf_order>: line {clause[0][0]}: after `=` a `writes` clause names the whole list by the use of a "
                    f"definition, and nothing after it (where the bytes are is said once, before `=`): write `{clause[0][1]}`"},
                    f"seed={seed}\n{other}")
                writes_refused += 1
            # Oracle 7: the name of a function does not show in what the compiler gives out
            kinds = {n: k for k, n in re.findall(r"(?m)^(inline fn|fn) (\w+)", src)}
            helpers = [n for n in kinds if n != entry_fn]
            self.assertTrue(helpers, f"seed={seed}")
            free = [b for b in sorted(hl_ast._INTRINSICS) if not re.search(_word(b), src)]
            plain = _lowered(src, entry_fn)
            for k, helper in enumerate(helpers):
                built_in = free[(seed * 7 + k) % len(free)]
                renamed, uses = re.subn(_word(helper), built_in, src)
                regular_called += kinds[helper] == "fn" and uses >= 2            # (a helper may be written and not used)
                want = _all_named(plain, helper, built_in)
                self.assertEqual(_lowered(renamed, entry_fn), want, f"seed={seed}: `{helper}` named `{built_in}` shows in the code\n{renamed}")
                renames += 1
            # Oracle 8: an instruction put among the statements of a function is refused as that, with its line
            at, ins, mixed = _with_an_instruction(src, seed)
            said = _refusals(mixed, entry_fn)
            self.assertEqual(len(said), 1, f"seed={seed}: {said}\n{mixed}")
            self.assertRegex(said[0], rf"line {at}\b[^`]*`{re.escape(ins)}`\)? is an instruction", f"seed={seed}\n{mixed}")
            self.assertIn(hl_ast.BOTH_KINDS, said[0], f"seed={seed}")
            # Oracle 9: a cast after the value of a `let`, and a `return` with its word left out, are refused as what
            # they are, at their lines; the `return` the refusal gives, put back, is the source
            at, with_cast = _with_a_cast(src, seed)
            said = _refusals(with_cast, entry_fn)
            self.assertEqual(len(said), 1, f"seed={seed}: {said}\n{with_cast}")
            self.assertRegex(said[0], rf"line {at}: `as u64` is no part of the language", f"seed={seed}\n{with_cast}")
            bare = _with_a_value_alone(src, seed)
            if bare is not None:
                at, value, with_value = bare
                said = _refusals(with_value, entry_fn)
                self.assertEqual(len(said), 1, f"seed={seed}: {said}\n{with_value}")
                self.assertIn(f"line {at}: `{value}` is a value, and a value alone is no statement: give it as the result (`return {value}`)", said[0], f"seed={seed}\n{with_value}")
                lines = with_value.split("\n")
                lines[at - 1] = lines[at - 1].replace(value, "return " + value)
                self.assertEqual("\n".join(lines), src, f"seed={seed}")
                values_alone += 1
            # Oracle 1: Completeness + Dual verification on both architectures
            for arch in ("x86_64", "arm64"):
                _dual_verify(src, entry_fn, arch, f"s{seed}")
        self.assertGreaterEqual(renames, N_SEEDS)
        self.assertGreaterEqual(values_alone, 1)
        self.assertGreaterEqual(writes_refused, 1)             # Oracle 6 ran
        self.assertGreaterEqual(regular_called, 1)             # the kind that was called with no frame

    def test_02_fault_injection_diagnostic_accuracy_oracle(self):
        """Inject controlled single defects into valid programs and assert `ode check` refuses
        with the right diagnostic category (never masking a trace leak as an overflow, never
        dropping compile-time guards, never accepting violated return bounds)."""
        # Defect A: `+%` followed by hidden-param trace leak on both arches
        for arch in ("x86_64", "arm64"):
            src_leak = """\
def chk(a, b, d) { if (a + b) % 4294967296 == d then 1 else 0 }
fn fault_wrap_leak(a: u64, b: u64, d: u64) -> u64
    returns chk(a, b, d)
    trace depends on nothing
    stack 0
{
    let s: u64 := (a +% b) & 4294967295
    if s == d { return 1 }
    return 0
}
"""
            with tempfile.TemporaryDirectory(prefix="ode_fi_leak_") as td:
                p = Path(td) / "leak.ode"
                p.write_text(src_leak, encoding="utf-8")
                r = ode_tool.run_check(str(p), target=arch)
                self.assertNotEqual(r["verdict"], "shown")
                diag = r.get("diagnostic", "").lower()
                self.assertIn("trace", diag, f"[{arch}] masked trace leak:\n{diag}")
                self.assertNotIn("cannot show:", diag, f"[{arch}] fake overflow:\n{diag}")

        # Defect B: Violated `-> u8` return bound must be refused
        src_bad_u8 = """\
fn bad_ret_u8(x: u64) -> u8
    requires x <= 500
    returns x
    trace depends on x
    stack 0
{
    return x
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_fi_u8_") as td:
            p = Path(td) / "u8.ode"
            p.write_text(src_bad_u8, encoding="utf-8")
            for arch in ("x86_64", "arm64"):
                r = ode_tool.run_check(str(p), target=arch)
                self.assertNotEqual(r["verdict"], "shown", f"[{arch}] violated `-> u8` passed!")

        # Defect C: `join` after mutating `while`'s `decreases` var gives compile-time error
        src_bad_j = """\
def cd(f, x) { if f == 0 then x else cd(f - 1, x) }
fn bad_j(fuel: u64, x: u64) -> u64
    requires fuel <= 10
    returns cd(fuel, x)
    trace depends on fuel, x
    stack 32
{
    var f: u64 := fuel
    while f > 0
        maintains cd(fuel, x) == cd(f, x)
        decreases f
    {
        f := f - 1
        join maintains cd(fuel, x) == cd(f, x)
    }
    return x
}
"""
        with self.assertRaises(ode_unified.UnifiedErr) as cm:
            p_j = ode_unified.parse_unified(src_bad_j, src="<fi_j>")
            ode_unified._select_impl(p_j["fns"][0], "x86_64", "<fi_j>")
        self.assertIn("decreases", str(cm.exception).lower())

        # Defect D: `&` in numeric spec gives `% 2^k` diagnostic
        src_amp = """\
fn bad_amp(x: u64) -> u64
    requires x <= 255
    returns x & 15
    trace depends on x
    stack 0
{
    return x & 15
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_fi_amp_") as td:
            p = Path(td) / "amp.ode"
            p.write_text(src_amp, encoding="utf-8")
            r = ode_tool.run_check(str(p), target="x86_64")
            self.assertNotEqual(r["verdict"], "shown")
            self.assertIn("% 2^k", r.get("diagnostic", ""))

        # Defect E: Branching on hidden `src[i]` inside `trace depends on n` must refuse on trace
        src_ct_leak = """\
def m8(src) { [if src[i] < 10 then 1 else 0 for i in 0..8] }
fn bad_ct_leak(out: n bytes, src: n bytes, n: number)
    requires n == 8, disjoint(out, src, 1)
    ensures out = m8(src)
    trace depends on n
    stack 0
{
    var i: u64 := 0
    while i < 8
        maintains i <= 8
        writes out[.. i] = m8(src)
        decreases 8 - i
    {
        if src[i] < 10 { out[i] := 1 } else { out[i] := 0 }
        i += 1
    }
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_fi_ctlk_") as td:
            p = Path(td) / "ctlk.ode"
            p.write_text(src_ct_leak, encoding="utf-8")
            for arch in ("x86_64", "arm64"):
                r = ode_tool.run_check(str(p), target=arch)
                self.assertNotEqual(r["verdict"], "shown")
                self.assertIn("trace", r.get("diagnostic", "").lower())

        # Defect F: Violated `returns ... below 64` bound must be refused
        src_bad_below = """\
fn bad_below(x: u8) -> u8
    returns x below 64
    trace depends on x
    stack 0
{
    return x
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_fi_bel_") as td:
            p = Path(td) / "bel.ode"
            p.write_text(src_bad_below, encoding="utf-8")
            for arch in ("x86_64", "arm64"):
                r = ode_tool.run_check(str(p), target=arch)
                self.assertNotEqual(r["verdict"], "shown", f"[{arch}] violated `below 64` passed!")

    def test_04_grammar_fuzzer_caught_regressions(self):
        """Targeted deterministic regressions for real bugs caught at $0 by the grammar fuzzer:
        1. `derive_eq` substituting newly derived unit integer equalities (`q == 0`) inside
           nested modulo arithmetic (`% 64` inside `% 2^32`) without needing an extra `join`.
        2. `stack(x86_64) var` passed to AND returned from a contracted branching `inline fn`.
        """
        src_nested_mod = """\
def h1_m(x) { if x < 20 then (x + 12) % 64 else (x + 15) % 64 }
def wloop_m(f, r, x) { if f == 0 then r else wloop_m(f - 1, (r + h1_m(x) + 8) % 4294967296, x) }
fn reg_nested_mod(fuel: u64, x: u8) -> u64
    requires fuel <= 8
    returns wloop_m(fuel, 5, x)
    trace depends on fuel, x
    stack 64
{
    var f: u64 := fuel
    var r: u64 := 5
    while f > 0
        maintains r <= 4294967295
        maintains wloop_m(fuel, 5, x) == wloop_m(f, r, x)
        decreases f
    {
        var hx: u64 := 0
        if x < 20 { hx := (x + 12) & 63 } else { hx := (x + 15) & 63 }
        r := (r + hx + 8) & 4294967295
        f := f - 1
    }
    return r
}
"""
        for arch in ("x86_64", "arm64"):
            _dual_verify(src_nested_mod, "reg_nested_mod", arch, "reg_mod")

        src_stk_inl = """\
def f_br(x) { if x < 20 then (x + 3) % 64 else if x < 80 then (x + 7) % 64 else (x + 11) % 64 }
inline fn br_inl(x: u32) -> u8
    returns f_br(x)
{
    if x < 20 { return (x + 3) & 63 }
    if x < 80 { return (x + 7) & 63 }
    return (x + 11) & 63
}
fn reg_stk_inl(b: u8) -> u64
    returns f_br(b)
    trace depends on b
    stack 64
{
    stack(x86_64) var saved: u64 := b
    stack(x86_64) var out_v: u64 := br_inl(saved)
    return out_v
}
"""
        for arch in ("x86_64", "arm64"):
            _dual_verify(src_stk_inl, "reg_stk_inl", arch, "reg_stk_inl")

        # 3. `verify2.py` tail-call `nvars` parity with `Core.lean` (`afterCall` allocates `len(reg_names)`)
        #    when post-tail-call spec expansion allocates new quotient/remainder vars!
        src_tail_v2 = """\
def t_mod(x) { if x < 29 then (x + 10) % 64 else (x + 13) % 64 }
def t_add(a, b) { a + b }
fn t_callee(a: u32, b: u8) -> u64
    returns t_add(a, b)
    trace depends on a, b
{
    return a + b
}
fn reg_tail_v2(x: u8) -> u64
    returns t_add(x, t_mod(x))
    trace depends on x
    stack 64
{
    var m: u64 := 0
    if x < 29 { m := (x + 10) & 63 } else { m := (x + 13) & 63 }
    return t_callee(x, m)
}
"""
        for arch in ("x86_64", "arm64"):
            _dual_verify(src_tail_v2, "reg_tail_v2", arch, "reg_tail_v2")

        # 4. Loop-invariant `let init_r := helper(...)` kept in `_emit_loop_place` + non-Var `u32` inline arg temp!
        src_inv_and_u32 = """\
def h_u32(x) { (x + 5) % 64 }
def init_s(v) { (v + v) % 4294967296 }
def w_inv(f, r, x) { if f == 0 then r else w_inv(f - 1, (r + h_u32(x)) % 4294967296, x) }
inline fn inl_u32(x: u32) -> u8
    returns h_u32(x)
{
    return (x + 5) & 63
}
fn init_fn(v: u32) -> u32
    returns init_s(v)
    trace depends on v
{
    return (v + v) & 4294967295
}
fn reg_inv_u32(buf: n bytes, n: number, fuel: u64) -> u64
    requires n == 16, fuel <= 4
    returns w_inv(fuel, init_s(buf[0]), buf[1])
    trace depends on buf, n, fuel
    stack 128
{
    let init_r := init_fn(buf[0])
    var f: u64 := fuel
    var r: u64 := init_r
    while f > 0
        maintains r <= 4294967295
        maintains w_inv(fuel, init_r, buf[1]) == w_inv(f, r, buf[1])
        decreases f
    {
        let hx := inl_u32(buf[1])
        r := (r + hx) & 4294967295
        f := f - 1
    }
    return r
}
"""
        for arch in ("x86_64", "arm64"):
            _dual_verify(src_inv_and_u32, "reg_inv_u32", arch, "reg_inv_u32")

        # 5. Explicit `join maintains` inside `inline fn` uses `spec_emap` (`src[i]`, not `__inl_1_arg_c`)!
        src_ct_join_inl = """\
def ct_s(c) { if 40 <= c && c <= 70 then c + 10 else c }
def ct_m(src) { [ct_s(src[i]) % 256 for i in 0..8] }
inline fn ct_f(c: u64, var dst: u64)
{
    let sh: u64 := c +% 10
    let m1: u64 := select(c <= 70, sh, c)
    dst := select(c >= 40, m1, c)
    join maintains dst == ct_s(c), dst <= 255
}
fn reg_ct_join_inl(src: n bytes, out: 8 bytes, n: number)
    requires n == 8, disjoint(src, out, 1)
    ensures out = ct_m(src)
    trace depends on n
    stack 0
{
    var i: u64 := 0
    while i < 8
        maintains i <= 8
        writes out[.. i] = ct_m(src)
        decreases 8 - i
    {
        var v: u64 := 0
        ct_f(src[i], v)
        out[i] := v
        i += 1
    }
}
"""
        for arch in ("x86_64", "arm64"):
            _dual_verify(src_ct_join_inl, "reg_ct_join_inl", arch, "reg_ct_join_inl")

        # 6. Causal regression for Scope Defect #2: `for k in 0..N unroll` must substitute `k`
        #    inside `join maintains`, inner `while maintains`/`decreases`, and `CheckStmt`
        #    while respecting shadowing and rejecting false invariants.
        for n_unroll in (1, 3):
            src_uj = (
                f"fn reg_unroll_join(x: u64) -> u64\n"
                f"    requires x <= 100\n"
                f"    returns x + {n_unroll}\n"
                f"    trace depends on x\n"
                f"{{\n"
                f"    var i: u64 := x\n"
                f"    for k in 0..{n_unroll} unroll {{\n"
                f"        i := i + 1\n"
                f"        join maintains i == x + k + 1\n"
                f"    }}\n"
                f"    return i\n"
                f"}}\n"
            )
            for arch in ("x86_64", "arm64"):
                _dual_verify(src_uj, "reg_unroll_join", arch, f"reg_uj_{n_unroll}")

        src_uw = """\
fn reg_unroll_while(x: u64) -> u64
    requires x <= 100
    returns x + 4
    trace depends on x
{
    var i: u64 := x
    for k in 0..2 unroll {
        var j: u64 := 0
        while j < 2
            maintains j <= 2, i == x + k * 2 + j
            decreases 2 - j
        {
            i := i + 1
            j := j + 1
        }
    }
    return i
}
"""
        for arch in ("x86_64", "arm64"):
            _dual_verify(src_uw, "reg_unroll_while", arch, "reg_uw")

        # Negative control: wrong unrolled join invariant (`x + k + 2` instead of `x + k + 1`) MUST be refused
        src_uj_bad = """\
fn reg_unroll_bad(x: u64) -> u64
    requires x <= 100
    returns x + 2
    trace depends on x
{
    var i: u64 := x
    for k in 0..2 unroll {
        i := i + 1
        join maintains i == x + k + 2
    }
    return i
}
"""
        with tempfile.TemporaryDirectory(prefix="ode_uj_bad_") as td:
            sp = Path(td) / "bad.ode"
            sp.write_text(src_uj_bad, encoding="utf-8")
            with self.assertRaises(ode_audit.PackProofError):
                ode_audit.pack_verified(
                    str(sp), out_obj=str(Path(td) / "b.o"), out_proof=str(Path(td) / "b.p"),
                    fn_name="reg_unroll_bad", target="x86_64", c_abi=True,
                )

        # Direct AST unit check: `_subst_stmts` substitutes `CheckStmt` and respects shadowing + `.k` fields
        sub_out = hl_ast._subst_stmts(
            [
                hl_ast.CheckStmt(["i == k + 1", "rec.k == k"], 1),
                hl_ast.LetStmt("k", "u64", hl_ast.Var("k", 2), False, 2),
                hl_ast.JoinStmt(["i == k"], 3),
            ],
            "k",
            7,
        )
        self.assertEqual(sub_out[0].facts, ["i == 7 + 1", "rec.k == 7"])
        self.assertEqual(sub_out[1].expr, hl_ast.Num(7, 2))
        self.assertEqual(sub_out[2].facts, ["i == k"])

    def test_03_random_malformed_programs_never_traceback(self):
        """60 random malformed/mutated programs must raise ONLY clean domain errors
        (`HLErr`, `UnifiedErr`, `ode.Err`, `ValueError`), NEVER `KeyError`/`IndexError`/`TypeError`."""
        rng = random.Random(99999)
        base_src, entry_fn, _, _ = gen_compositional_program(0)
        lines = base_src.splitlines()
        mutations = [
            lambda ls: [l.replace("-> u64", "-> u16", 1) for l in ls],
            lambda ls: [l.replace(": u64", ": u32", 1) for l in ls],
            lambda ls: [l.replace("==", "=", 1) if "maintains" in l else l for l in ls],
            lambda ls: [l.replace("join maintains", "join maintains nonexistent_var ==", 1) for l in ls],
            lambda ls: [l.replace("return ", "return unknown_fn(", 1) for l in ls],
            lambda ls: ls[:-3] + ["}"],
            lambda ls: [l.replace("stack ", "stack -5 // ", 1) for l in ls],
            lambda ls: [l.replace("let ", "stack let ", 1) for l in ls],
            lambda ls: [l.replace("(", "((", 1) for l in ls],
            lambda ls: [l.replace(":=", "==", 1) for l in ls],
        ]
        for idx in range(60):
            mut_ls = list(lines)
            if idx < len(mutations):
                mut_ls = mutations[idx](mut_ls)
            else:
                # Random token/line perturbation
                k = rng.randrange(len(mut_ls))
                op = rng.choice(["drop", "dup", "bad_ty", "bad_op", "trunc"])
                if op == "drop":
                    mut_ls.pop(k)
                elif op == "dup":
                    mut_ls.insert(k, mut_ls[k])
                elif op == "bad_ty":
                    mut_ls[k] = mut_ls[k].replace("u64", rng.choice(["u16", "i32", "f64", "bool"]))
                elif op == "bad_op":
                    mut_ls[k] = mut_ls[k].replace("+", rng.choice(["++", "&&", "||", ";"]))
                else:
                    mut_ls[k] = mut_ls[k][: max(0, len(mut_ls[k]) // 2)]
            mut_src = "\n".join(mut_ls) + "\n"
            for arch in ("x86_64", "arm64"):
                try:
                    p = ode_unified.parse_unified(mut_src, src=f"<mut_{idx}>", c_abi_fn=entry_fn)
                    for fn_rec in p["fns"]:
                        ode_unified._select_impl(fn_rec, arch, f"<mut_{idx}>")
                except (hl_ast.HLErr, ode_unified.UnifiedErr, ode.Err, ValueError):
                    pass
                except Exception as exc:
                    self.fail(
                        f"Malformed mutation #{idx} ({arch}) crashed with {type(exc).__name__}: {exc}\n{mut_src[:600]}"
                    )


if __name__ == "__main__":
    unittest.main()
