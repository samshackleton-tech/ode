#!/usr/bin/env pypy3
"""End-to-end proof-carrying compiler & prover fuzzer for High-Level Ode (`lang/ode_hl.py`, `proof-core/prove.py`).

Uses `odeverify` and `verify2.py` as an automatic $0 bug oracle: every generated valid HL program
must pass:
  1. High-Level Ode lowering + `hl_place.verify_lowered_invariants(...)`,
  2. `ode_audit.pack_verified(..., verifier="both")` (Lean `odeverify` AND Python `verify2.py` == `shown`),
  3. Across BOTH `x86_64` and `arm64`.

Default CI seed count is fast (~10s on a multi-core machine). Set `ODE_FUZZ_SEEDS=30` for deep bug hunts.
"""
import os
import random
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for p in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck")):
    if p not in sys.path:
        sys.path.insert(0, p)

import hl_place  # noqa: E402
import ode_audit  # noqa: E402
import ode_hl  # noqa: E402
import ode_tool  # noqa: E402
import ode_unified  # noqa: E402

N_SEEDS = int(os.environ.get("ODE_FUZZ_SEEDS", "4"))


def _pack_both(src, fn_name, arch, prefix="pfuzz"):
    with tempfile.TemporaryDirectory(prefix=f"ode_{prefix}_{arch}_") as td:
        sp = Path(td) / f"{fn_name}.ode"
        sp.write_text(src, encoding="utf-8")
        oo = str(Path(td) / f"{fn_name}.o")
        op = str(Path(td) / f"{fn_name}.proof")
        res = ode_audit.pack_verified(
            str(sp), None, oo, op, fn_name=fn_name, target=arch,
            c_abi=True, verifier="both",
        )
        if res.get("verdict") != "shown":
            raise AssertionError(f"{prefix}/{arch} failed: {res}\n--- SOURCE ---\n{src}")
        return res


class TestHighLevelProofFuzz(unittest.TestCase):
    def test_01_multi_buffer_u8_u32_loops_and_dead_alias_both_arches(self):
        """Random valid multi-buffer `.u32`/`.u8` programs with shared spec helper `u32_at`
        across TWO buffers (`rows` and `step`), dead-register alias expansion, and `for` loops."""
        for seed in range(N_SEEDS):
            rng = random.Random(1000 + seed)
            lanes = rng.choice([2, 3, 4])
            stride = lanes * 4
            off_a = rng.choice([0, 4])
            off_b = 4 if off_a == 0 else 0
            use_stack_tmp = rng.choice([False, True])
            extra_chk = rng.choice([False, True])
            stk_decl = "stack let tmp_v: u64 := cur + 1" if use_stack_tmp else "let tmp_v: u64 := cur + 1"
            guard_line = "if tmp_v == 0 { return 0 }" if extra_chk else ""
            src = f"""\
def u32_at(b, off) {{
    b[off] + 256 * b[off + 1] + 65536 * b[off + 2] + 16777216 * b[off + 3]
}}
def row_eq_from(rows, base_a, base_b, k) {{
    if k >= {lanes} then 1
    else if u32_at(rows, base_a + k * 4) != u32_at(rows, base_b + k * 4) then 0
    else row_eq_from(rows, base_a, base_b, k + 1)
}}
def check_pair(rows, step, cur) {{
    if u32_at(step, {off_a}) >= cur then 0
    else if u32_at(step, {off_b}) >= cur then 0
    else row_eq_from(rows, u32_at(step, {off_a}) * {stride}, u32_at(step, {off_b}) * {stride}, 0)
}}
fn fuzz_pair_{seed}(rows: rn bytes, rn: number, step: sn bytes, sn: number, cur: number) -> u64
    requires rn <= 4096, 8 <= sn, (cur + 1) * {stride} <= rn
    returns check_pair(rows, step, cur)
    trace depends on rows, rn, step, sn, cur
    stack 128
{{
    {stk_decl}
    {guard_line}
    let ia: u64 := step.u32({off_a})
    let ib: u64 := step.u32({off_b})
    if ia >= cur || ib >= cur {{ return 0 }}
    let ba: u64 := ia * {stride}
    let bb: u64 := ib * {stride}
    for k in 0..{lanes}
        maintains row_eq_from(rows, ba, bb, 0) == row_eq_from(rows, ba, bb, k)
    {{
        let va: u64 := rows.u32(ba + k * 4)
        let vb: u64 := rows.u32(bb + k * 4)
        if va != vb {{ return 0 }}
    }}
    return 1
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src, f"fuzz_pair_{seed}", arch, prefix=f"f1_s{seed}")

    def test_02_stack_var_while_join_calls_and_reg_owner_both_arches(self):
        """Random valid programs mixing pre-loop & in-loop `stack var`, non-tail helper calls
        with permuted arguments, `join maintains`, `select`, and `while` loops."""
        for seed in range(N_SEEDS):
            rng = random.Random(2000 + seed)
            k1 = rng.randint(1, 7)
            k2 = rng.randint(1, 7)
            mask = rng.choice([255, 65535])
            use_wrap = rng.choice([False, True])
            add_op = "+%" if use_wrap else "+"
            src = f"""\
def mix2(a, b) {{
    ((a * {k1} + b * {k2}) % {mask + 1})
}}
def acc_loop(buf, cnt, t, acc) {{
    if t >= cnt then acc
    else acc_loop(buf, cnt, t + 1, (acc + mix2(buf[t], buf[t + 1])) % {mask + 1})
}}
def acc_spec(buf, cnt) {{
    acc_loop(buf, cnt, 0, 0)
}}
fn helper_mix_{seed}(a: number, b: number) -> u64
    requires a <= 255, b <= 255
    returns mix2(a, b)
    trace depends on a, b
{{
    let s: u64 := (a * {k1} {add_op} b * {k2}) & {mask}
    return s
}}
fn fuzz_loop_{seed}(buf: n bytes, n: number, cnt: number) -> u64
    requires n <= 4096, cnt <= 64, cnt + 1 <= n
    returns acc_spec(buf, cnt)
    trace depends on buf, n, cnt
    stack 256
{{
    stack let pre_lim: u64 := cnt + 1
    var t: u64 := 0
    var acc: u64 := 0
    while t < cnt
        maintains t <= cnt, acc <= {mask}
        maintains acc_loop(buf, cnt, t, acc) == acc_spec(buf, cnt)
        decreases cnt - t
    {{
        let b0: u64 := buf[t]
        let b1: u64 := buf[t + 1]
        stack let step_tag: u64 := t + 1
        let m: u64 := helper_mix_{seed}(b0, b1)
        join maintains t < cnt, t + 1 <= cnt, acc <= {mask},
                       m == mix2(buf[t], buf[t + 1]),
                       acc_loop(buf, cnt, t, acc) == acc_spec(buf, cnt)
        let nxt: u64 := (acc +% m) & {mask}
        acc := select(step_tag >= 1, nxt, 0)
        t += 1
    }}
    let done: u64 := select(pre_lim >= 1, acc, 0)
    return done
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src, f"fuzz_loop_{seed}", arch, prefix=f"f2_s{seed}")

    def test_03_simd_u32x4_inline_buf_and_verify2_both_arches(self):
        """Random valid 128-bit `u32x4` SIMD kernels with nested expressions, 32-bit rotates,
        `inline fn` with `var`/`const` params, stack `buf` + `stack var`, dual-verified by `odeverify` & `verify2.py`."""
        for seed in range(N_SEEDS):
            rng = random.Random(3000 + seed)
            sh_rot = rng.choice([2, 7, 8, 12, 16, 19, 25])
            sh_r = rng.choice([3, 5, 10, 13])
            op_mid = rng.choice(["^", "+%"])
            use_stack_vec = rng.choice([False, True])
            s_decl = "stack var mid: u32x4 := t0" if use_stack_vec else "var mid: u32x4 := t0"
            spec_op = "^" if op_mid == "^" else "+"
            src = f"""\
def mix_w(x, y) {{
    (((x + y) >>> {sh_rot}) ^ (y >> {sh_r})) {spec_op} (x & y)
}}
def simd_spec(inp) {{
    [mix_w(inp[i], inp[i + 4]) for i in 0..8]
}}
inline fn mix_pair(var dst: u32x4, b: u32x4, const kr: u64, const ks: u64) {{
    let a0: u32x4 := dst +% b
    let rot: u32x4 := (a0 >> kr) | (a0 << (32 - kr))
    let s2: u32x4 := b >> ks
    let m: u32x4 := dst & b
    dst := (rot ^ s2) {op_mid} m
}}
fn fuzz_simd_{seed}(out: 32 bytes, inp: 48 bytes)
    requires disjoint(out, inp, 1)
    ensures out = bytes_of(simd_spec(words(inp)))
    stack 256
{{
    buf scratch[32] align 16
    for q in 0..2 unroll {{
        var t0: u32x4 := inp.u32x4(16 * q)
        let t1: u32x4 := inp.u32x4(16 * q + 16)
        mix_pair(t0, t1, {sh_rot}, {sh_r})
        {s_decl}
        scratch.u32x4(16 * q) := mid
    }}
    out.u32x4(0) := scratch.u32x4(0)
    out.u32x4(16) := scratch.u32x4(16)
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src, f"fuzz_simd_{seed}", arch, prefix=f"f3_s{seed}")

    def test_04_arena_slicing_prefetch_and_per_target_requires_both_arches(self):
        """Random valid runtime arena slicing + hardware `prefetch_l1` + per-target 64B/128B
        `for <arch> requires ...` contracts dual-verified on both architectures."""
        for seed in range(N_SEEDS):
            rng = random.Random(4000 + seed)
            use_nta = rng.choice([False, True])
            pf_call = "prefetch_nta(a, 0)" if use_nta else "prefetch_l1(a, 0)"
            n_words = rng.choice([2, 4])
            src = f"""\
def u32_le(b, off) {{
    b[off] + 256 * b[off + 1] + 65536 * b[off + 2] + 16777216 * b[off + 3]
}}
def all_match(b, k) {{
    if k >= {n_words} then 1
    else if u32_le(b, k * 4) == 0 then 0
    else all_match(b, k + 1)
}}
def arena_ok(a, split_b) {{
    if all_match(a[0 .. split_b], 0) == 0 then 0
    else all_match(a[split_b .. len(a)], 0)
}}
fn scan_half_{seed}(sub: m bytes, m: number) -> u64
    requires 64 <= m, m <= 4096
    returns all_match(sub, 0)
    trace depends on sub, m
{{
    for k in 0..{n_words}
        maintains all_match(sub, 0) == all_match(sub, k)
    {{
        if sub.u32(k * 4) == 0 {{ return 0 }}
    }}
    return 1
}}
fn fuzz_arena_{seed}(a: n bytes, n: number, split_b: number) -> u64
    requires n <= 4096
    returns arena_ok(a, split_b)
    trace depends on a, n, split_b
    stack 256
for x86_64 requires aligned(a, 64), aligned(split_b, 64), 64 <= split_b, split_b + 64 <= n {{
    {pf_call}
    if scan_half_{seed}(a, split_b) == 0 {{ return 0 }}
    return scan_half_{seed}(a + split_b, n - split_b)
}}
for arm64 requires aligned(a, 128), aligned(split_b, 128), 128 <= split_b, split_b + 128 <= n {{
    {pf_call}
    if scan_half_{seed}(a, split_b) == 0 {{ return 0 }}
    return scan_half_{seed}(a + split_b, n - split_b)
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src, f"fuzz_arena_{seed}", arch, prefix=f"f4_s{seed}")

    def test_05_invariant_verifier_kills_all_6_planted_faults(self):
        """Causal fault-planting witness: `hl_place.verify_lowered_invariants` kills 6/6
        synthetic compiler faults across both architectures."""
        def mk_low(**kw):
            base = dict(
                fn_name="planted",
                arch="x86_64",
                _live_temps={},
                _vec_scratch_held=set(),
                var_loc={"x": ("reg", "rdi")},
                var_ty={"x": "u64"},
                _interf={},
                _stack_interf={},
                callee_saved=[],
                frame_bytes=0,
            )
            base.update(kw)
            return SimpleNamespace(**base)

        # Clean baseline passes
        hl_place.verify_lowered_invariants(mk_low(), ["mov rax, rdi", "ret"])

        # Fault 1a/1b: leaked scalar or vector scratch register
        with self.assertRaises(hl_place.HLInvariantError):
            hl_place.verify_lowered_invariants(mk_low(_live_temps={"r10": "leaked"}), ["ret"])
        with self.assertRaises(hl_place.HLInvariantError):
            hl_place.verify_lowered_invariants(mk_low(_vec_scratch_held={"xmm15"}), ["ret"])

        # Fault 2a/2b: scratch/forbidden register assigned to named variable (x86 r10, arm64 v8)
        with self.assertRaises(hl_place.HLInvariantError):
            hl_place.verify_lowered_invariants(mk_low(var_loc={"x": ("reg", "r10")}), ["ret"])
        with self.assertRaises(hl_place.HLInvariantError):
            hl_place.verify_lowered_invariants(mk_low(arch="arm64", var_loc={"v": ("reg", "v8")}), ["ret"])

        # Fault 3: xmm3 / zmm3 aliasing between interfering variables on x86-64
        with self.assertRaises(hl_place.HLInvariantError):
            hl_place.verify_lowered_invariants(
                mk_low(
                    var_loc={"a": ("reg", "xmm3"), "b": ("reg", "zmm3")},
                    _interf={"a": {"b"}, "b": {"a"}},
                ),
                ["ret"],
            )

        # Fault 4: `first.frame` loop stack-slot overlap between pre-loop and in-loop `stack var`
        with self.assertRaises(hl_place.HLInvariantError):
            hl_place.verify_lowered_invariants(
                mk_low(
                    var_loc={"pre": ("spill", 0), "inner": ("spill", 0)},
                    var_ty={"pre": "u64", "inner": "u64"},
                    _stack_interf={"pre": {"inner"}, "inner": {"pre"}},
                ),
                ["ret"],
            )

        # Fault 5: two adjacent `place { ... }` blocks at the exact same PC
        with self.assertRaises(hl_place.HLInvariantError):
            hl_place.verify_lowered_invariants(
                mk_low(),
                ["place {", "    fact 0 <= rdi", "}", "@L1:", "place {", "    fact 0 <= rdi", "}", "ret"],
            )

        # Fault 6a/6b: broken epilogue symmetry on x86_64 and arm64
        with self.assertRaises(hl_place.HLInvariantError):
            hl_place.verify_lowered_invariants(
                mk_low(callee_saved=["rbx"], frame_bytes=16),
                ["push rbx", "sub rsp, 16", "pop rbx", "ret"],  # missing `add rsp, 16`!
            )
        with self.assertRaises(hl_place.HLInvariantError):
            hl_place.verify_lowered_invariants(
                mk_low(arch="arm64", var_loc={"x": ("reg", "x0")}, frame_bytes=32),
                ["sub sp, sp, 32", "mov x0, 1", "ret"],  # missing `add sp, sp, 32`!
            )

    def test_06_invalid_program_diagnostic_fuzz_zero_tracebacks(self):
        """Malformed/invalid HL programs always raise clean `UnifiedErr`/`HLErr` with exact
        file/line/fn context and never emit banned stale hints or stray Python errors."""
        bad_cases = [
            ("no_post", "fn f(x: number) -> u64\n  requires x <= 10\n  trace depends on x\n{\n  return x\n}\n", "postcondition"),
            ("no_len", "fn f(buf: n bytes) -> u64\n  returns buf[0]\n  trace depends on buf\n{\n  return buf[0]\n}\n", "buffer length `n`"),
            ("single_eq", "fn f(x: number) -> u64\n  returns x\n  stack 0\n{\n  var y: u64 := x\n  join maintains y = x\n  return y\n}\n", "uses `==`"),
            ("or_maintains", "fn f(x: number) -> u64\n  returns x\n  stack 0\n{\n  var y: u64 := x\n  join maintains y == 0 || y == 1\n  return y\n}\n", "`||`"),
            ("neq_maintains", "fn f(x: number) -> u64\n  returns x\n  stack 0\n{\n  var y: u64 := x\n  join maintains y != 0\n  return y\n}\n", "`!=`"),
            ("bool_ensures", "fn f(x: number) -> u64\n  returns x\n  ensures x < 10\n  stack 0\n{\n  return x\n}\n", "unsupported boolean `ensures`"),
            ("rec_nodec", "def g(k) { if k == 0 then 0 else g(k - 1) }\nfn f(k: number) -> u64\n  returns g(k)\n  stack 64 + 64 * k\n{\n  if k == 0 { return 0 }\n  return f(k - 1)\n}\n", "decreases"),
            ("sym_stk_small", "def g(k) { if k == 0 then 0 else g(k - 1) }\nfn f(k: number) -> u64\n  returns g(k)\n  decreases k\n  stack 8 + 64 * k\n{\n  stack let a: u64 := k + 1\n  stack let b: u64 := a + 1\n  if k == 0 { return b - 2 }\n  return f(k - 1)\n}\n", "exceeding base 8"),
            ("vec_stack_var_maintains", "fn f(buf: 16 bytes) -> u64\n  returns 0\n  stack 64\n{\n  stack var v: u32x4 := load_u32x4(buf, 0)\n  join maintains v == 0\n  return 0\n}\n", "cannot be named directly"),
        ]
        for label, src, expect in bad_cases:
            got_err = None
            try:
                p = ode_unified.parse_unified(src, src=f"<{label}>")
                ode_unified.extract_spec(p, target_key="x86_64", src=f"<{label}>")
                ode_unified._select_impl(p["fns"][0], "x86_64", f"<{label}>")
            except (ode_unified.UnifiedErr, ode_hl.HLErr) as exc:
                got_err = str(exc)
            self.assertIsNotNone(got_err, f"{label} unexpectedly succeeded!")
            self.assertIn(expect, got_err, f"{label}: expected {expect!r} in {got_err!r}")
            self.assertNotIn("`ensures` range", got_err)
            self.assertNotIn("Traceback", got_err)

    def test_07_nested_inline_select_wrap_branch_and_arg_cycle_calls(self):
        """Nasty proof-carrying stress family: 3-way argument-cycle calls (`swap3(c, a, b)`),
        nested `if/else` with early returns, value-returning contracted `inline fn`s, `select`,
        and wrapping `-%` / `+%` dual-verified on both architectures."""
        for seed in range(N_SEEDS):
            rng = random.Random(7000 + seed)
            lo = rng.randint(10, 80)
            span = rng.randint(5, 30)
            hi = lo + span
            k_a = rng.randint(1, 5)
            k_b = rng.randint(1, 5)
            use_stack = rng.choice([False, True])
            stk_a = "stack let st_k: u64 := b + 1" if use_stack else "let st_k: u64 := b + 1"
            src = f"""\
def in_band(c) {{
    if {lo} <= c && c <= {hi} then c - {lo} + 1 else 0
}}
def comb3(x, y, z) {{
    in_band(x) * {k_a} + y * {k_b} + z
}}
def top_spec(a, b, c) {{
    if a > 255 then 0
    else if b > 255 then 0
    else if c > 255 then 0
    else comb3(c, a, b)
}}
inline fn band_inl(c: u64) -> u64
    requires c <= 255
    returns in_band(c)
{{
    return select((c -% {lo}) <= {span}, c -% {lo - 1}, 0)
}}
fn swap3_{seed}(x: number, y: number, z: number) -> u64
    requires x <= 255, y <= 255, z <= 255
    returns comb3(x, y, z)
    trace depends on y, z
{{
    let bx: u64 := band_inl(x)
    return bx * {k_a} + y * {k_b} + z
}}
fn fuzz_cycle_{seed}(a: number, b: number, c: number) -> u64
    returns top_spec(a, b, c)
    trace depends on a, b, c
    stack 128
{{
    if a > 255 {{ return 0 }}
    if b > 255 {{ return 0 }}
    if c > 255 {{ return 0 }}
    {stk_a}
    var r: u64 := 0
    if st_k >= 1 {{
        r := swap3_{seed}(c, a, b)
    }} else {{
        return 0
    }}
    join maintains a <= 255, b <= 255, c <= 255, r == comb3(c, a, b)
    return r
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src, f"fuzz_cycle_{seed}", arch, prefix=f"f7_s{seed}")

    def test_08_u64_loads_and_streaming_stores_both_arches(self):
        """Exercises `.u64` read-only dynamic load pure-alias inheritance across `for` loops
        plus aligned non-temporal streaming stores (`stream_u32x4` on x86_64, `stream_u32x4x2` on arm64)."""
        for seed in range(N_SEEDS):
            rng = random.Random(8000 + seed)
            k_lanes = rng.choice([2, 3])
            # 1. `.u64(0)` read-only dynamic load preserved across a `for` loop
            src_u64 = f"""\
def u64_at(b, off) {{
    b[off] + 256 * b[off + 1] + 65536 * b[off + 2] + 16777216 * b[off + 3]
    + 4294967296 * b[off + 4] + 1099511627776 * b[off + 5]
    + 281474976710656 * b[off + 6] + 72057594037927936 * b[off + 7]
}}
def match_u64_from(arr, want, k) {{
    if k >= {k_lanes} then 1
    else if u64_at(arr, k * 8) != want then 0
    else match_u64_from(arr, want, k + 1)
}}
def check_u64(arr, hdr) {{
    match_u64_from(arr, u64_at(hdr, 0), 0)
}}
fn fuzz_u64_{seed}(arr: n bytes, n: number, hdr: m bytes, m: number) -> u64
    requires n <= 4096, {k_lanes * 8} <= n, 8 <= m, m <= 4096
    returns check_u64(arr, hdr)
    trace depends on arr, n, hdr, m
    stack 64
{{
    let target: u64 := hdr.u64(0)
    for k in 0..{k_lanes}
        maintains match_u64_from(arr, target, 0) == match_u64_from(arr, target, k)
    {{
        if arr.u64(k * 8) != target {{ return 0 }}
    }}
    return 1
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src_u64, f"fuzz_u64_{seed}", arch, prefix=f"f8u64_s{seed}")

            # 2. Aligned streaming stores on both targets
            rot = rng.choice([7, 12, 16])
            src_stream = f"""\
def rot_copy(w) {{
    [(w[i] >>> {rot}) for i in 0..8]
}}
fn fuzz_stream_{seed}(out: 32 bytes, inp: 32 bytes)
    requires disjoint(out, inp, 64), aligned(out, 16)
    ensures out = bytes_of(rot_copy(words(inp)))
    stack 0
for x86_64 {{
    let v0: u32x4 := inp.u32x4(0)
    let v1: u32x4 := inp.u32x4(16)
    let r0: u32x4 := (v0 >> {rot}) | (v0 << {32 - rot})
    let r1: u32x4 := (v1 >> {rot}) | (v1 << {32 - rot})
    stream_u32x4(out, 0, r0)
    stream_u32x4(out, 16, r1)
}}
for arm64 {{
    let v0: u32x4 := inp.u32x4(0)
    let v1: u32x4 := inp.u32x4(16)
    let r0: u32x4 := (v0 >> {rot}) | (v0 << {32 - rot})
    let r1: u32x4 := (v1 >> {rot}) | (v1 << {32 - rot})
    stream_u32x4x2(out, 0, r0, r1)
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src_stream, f"fuzz_stream_{seed}", arch, prefix=f"f8st_s{seed}")

    def test_09_nested_calls_and_writes_loop_dual_verify_fuzz(self):
        """Exercises nested `BinOp(Call, Call)` with wrapping `+%` + `& 0xffffffff` returning
        `(f(a, wa) + f(b, wb)) % 2^32` (asymmetric explicit-row `returns` parity between `odeverify`
        and `verify2.py`) plus `for` loops with `writes out[.. i]` and loop-local `stack var`s."""
        for seed in range(N_SEEDS):
            rng = random.Random(9000 + seed)
            k_hi = rng.choice([2, 3])
            c_add = rng.randint(1, 15)
            # 1. Nested `BinOp(Call, Call)` returning `(f0 + f0) % 2^32`
            src_calls = f"""\
def sc_{seed}(v, w) {{
    if w == 1 then (v + {c_add}) % 4294967296
    else (v + v + {c_add}) % 4294967296
}}
fn h_sc_{seed}(v: u64, w: u64) -> u64
    requires 1 <= w, w <= 2, v <= 1000000
    returns sc_{seed}(v, w)
    trace depends on v, w
{{
    if w == 1 {{ return (v + {c_add}) & 4294967295 }}
    else {{ return (v + v + {c_add}) & 4294967295 }}
}}
fn fuzz_ncall_{seed}(a: u64, wa: u64, b: u64, wb: u64) -> u64
    requires 1 <= wa, wa <= 2, 1 <= wb, wb <= 2
    requires a <= 1000000, b <= 1000000
    returns (sc_{seed}(a, wa) + sc_{seed}(b, wb)) % 4294967296
    trace depends on a, wa, b, wb
{{
    let s := (h_sc_{seed}(a, wa) +% h_sc_{seed}(b, wb)) & 4294967295
    return s
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src_calls, f"fuzz_ncall_{seed}", arch, prefix=f"f9c_s{seed}")

            # 2. `for` loop with `writes out[.. i]` + loop-local `stack var` (exercises `st.writes` tuple guard!)
            k_xor = rng.randint(1, 7)
            src_wloop = f"""\
def add_bytes_{seed}(src) {{
    [(src[j] + {k_xor}) % 256 for j in 0..32]
}}
fn fuzz_wloop_{seed}(out: 32 bytes, src: n bytes, n: number) -> u64
    requires disjoint(out, src, 1), 32 <= n, n <= 32
    ensures out = add_bytes_{seed}(src)
    returns 1
    trace depends on n
    stack 64
{{
    for i in 0..32
        writes out[.. i] = add_bytes_{seed}(src)
    {{
        stack var b: u64 := (src[i] + {k_xor}) & 255
        out[i] := b
    }}
    return 1
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src_wloop, f"fuzz_wloop_{seed}", arch, prefix=f"f9w_s{seed}")

    def test_10_bounded_returns_dual_verify_fuzz(self):
        """Randomized `-> u32`, `-> u8`, and `returns E below K` helpers combined with exact `+`
        (no `+%`) and tail calls, dual-verified by `odeverify` and `verify2.py` on both arches."""
        for seed in range(N_SEEDS):
            rng = random.Random(10000 + seed)
            mask = rng.choice([15, 31, 63, 127])
            lim = mask + 1
            c_add = rng.randint(1, 9)
            src = f"""\
def mix_b_{seed}(x, y) {{
    if x < 100 then (x + y + {c_add}) % {lim}
    else (y + {c_add}) % {lim}
}}
fn h_b_{seed}(x: u64, y: u64) -> u8
    requires x <= 1000, y <= 1000
    returns mix_b_{seed}(x, y) below {lim}
    trace depends on x, y
{{
    if x < 100 {{ return (x + y + {c_add}) & {mask} }}
    else {{ return (y + {c_add}) & {mask} }}
}}
fn fuzz_bret_{seed}(a: u64, b: u64, c: u64, d: u64) -> u32
    requires a <= 1000, b <= 1000, c <= 1000, d <= 1000
    returns mix_b_{seed}(a, b) * 4 + mix_b_{seed}(c, d)
    trace depends on a, b, c, d
{{
    return h_b_{seed}(a, b) * 4 + h_b_{seed}(c, d)
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src, f"fuzz_bret_{seed}", arch, prefix=f"f10_s{seed}")

    def test_11_v15_seq_join_u32_and_many_params_fuzz(self):
        """Randomized fuzz coverage for all v15 structural bug classes:
        - two sequential `join maintains` inside a `for` loop with `!=` early-return (`active_facts`
          inheritance + `prove.py` `branch_neq` `furthest_root` backtracking),
        - `u32` parameter normalization paired with `-> u32` return bounds,
        - private Ode-to-Ode helpers with 7..10 parameters on both `x86_64` (>6) and `arm64` (>8)
          called with live values across the call."""
        for seed in range(N_SEEDS):
            rng = random.Random(11000 + seed)
            n_lanes = rng.choice([2, 3])
            w1 = rng.choice([2, 3])
            w2 = rng.choice([2, 3])
            n_params = rng.choice([7, 8, 9, 10])
            pnames = [f"p{i}" for i in range(n_params)]
            p_decl = ", ".join(f"{p}: u32" if i % 2 == 0 else f"{p}: u8" for i, p in enumerate(pnames))
            p_req = ", ".join(f"{p} <= 1000" for i, p in enumerate(pnames) if i % 2 == 0)
            p_sum = " + ".join(pnames)
            p_args = ", ".join(f"buf[{i}]" for i in range(n_params))

            # 1. Sequential `join maintains` inside `for` + `u32` params + `!=` early return
            src_join = f"""\
def sc11_{seed}(v, w) {{
    if w == 1 then v
    else if w == 2 then (v + v) % 4294967296
    else (v + v + v) % 4294967296
}}
def cb11_{seed}(a, wa, b, wb) {{
    (sc11_{seed}(a, wa) + sc11_{seed}(b, wb)) % 4294967296
}}
def m11_{seed}(rows, k) {{
    if k >= {n_lanes} then 1
    else if (rows[k * 4] + 256 * rows[k * 4 + 1] + 65536 * rows[k * 4 + 2] + 16777216 * rows[k * 4 + 3])
            != cb11_{seed}(rows[16 + k * 4], {w1}, rows[20 + k * 4], {w2})
         then 0
    else m11_{seed}(rows, k + 1)
}}
fn fuzz_sjoin_{seed}(rows: n bytes, n: number, wa: u32, wb: u32) -> u64
    requires n == 36, wa == {w1}, wb == {w2}
    returns m11_{seed}(rows, 0)
    trace depends on rows, n, wa, wb
    stack 64
{{
    for k in 0..{n_lanes}
        maintains m11_{seed}(rows, 0) == m11_{seed}(rows, k)
    {{
        let d: u64 := rows.u32(k * 4)
        let a: u64 := rows[16 + k * 4]
        let b: u64 := rows[20 + k * 4]
        var sa: u64 := 0
        if wa == 1 {{ sa := a }}
        else if wa == 2 {{ sa := (a + a) & 4294967295 }}
        else {{ sa := (a + a + a) & 4294967295 }}
        join maintains sa == sc11_{seed}(a, wa), sa <= 4294967295
        var sb: u64 := 0
        if wb == 1 {{ sb := b }}
        else if wb == 2 {{ sb := (b + b) & 4294967295 }}
        else {{ sb := (b + b + b) & 4294967295 }}
        join maintains sb == sc11_{seed}(b, wb), sb <= 4294967295
        let sum: u64 := sa + sb
        var s: u64 := sum
        if sum >= 4294967296 {{ s := sum - 4294967296 }}
        join maintains s == cb11_{seed}(a, wa, b, wb), s <= 4294967295
        if d != s {{ return 0 }}
    }}
    return 1
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src_join, f"fuzz_sjoin_{seed}", arch, prefix=f"f11j_s{seed}")

            # 2. Private Ode-to-Ode helper with 7..10 params (`u32` + `u8`) called with live caller values
            src_many = f"""\
def sum_many_{seed}({", ".join(pnames)}) {{
    {p_sum}
}}
fn h_many_{seed}({p_decl}) -> u32
    requires {p_req}
    returns sum_many_{seed}({", ".join(pnames)})
    trace depends on {", ".join(pnames)}
{{
    return {p_sum}
}}
fn fuzz_many_{seed}(buf: n bytes, n: number) -> u64
    requires n == 16
    returns sum_many_{seed}({p_args}) + buf[14] + buf[15]
    trace depends on buf, n
    stack 128
{{
    let keep0: u64 := buf[14]
    let keep1: u64 := buf[15]
    let s: u64 := h_many_{seed}({p_args})
    return s + keep0 + keep1
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src_many, f"fuzz_many_{seed}", arch, prefix=f"f11m_s{seed}")

            # 3. `inline fn -> u32` + `returns E below N` with omitted caller type and exact `+`
            cap = rng.choice([32, 64, 128])
            src_inl = f"""\
def pick11_{seed}(b, x, y) {{ if b == 0 then x else y }}
inline fn h_inl11_{seed}(b: u64, x: u32, y: u32) -> u32
    requires b <= 1
    returns pick11_{seed}(b, x, y)
{{
    if b == 0 {{ return x }}
    return y
}}
inline fn h_cap11_{seed}(c: u8) -> u8
    returns c % {cap} below {cap}
{{
    if c < {cap} {{ return c }}
    return c & {cap - 1}
}}
fn fuzz_inl11_{seed}(b: u64, x: u32, y: u32, c: u8) -> u64
    requires b <= 1
    returns pick11_{seed}(b, x, y) + (c % {cap})
    trace depends on b, x, y, c
    stack 64
{{
    let v := h_inl11_{seed}(b, x, y)
    let w := h_cap11_{seed}(c)
    return v + w
}}
"""
            for arch in ("x86_64", "arm64"):
                _pack_both(src_inl, f"fuzz_inl11_{seed}", arch, prefix=f"f11i_s{seed}")


if __name__ == "__main__":
    unittest.main()
