#!/usr/bin/env python3
"""Self-enforcing TDD feature x target x anti-cleverness ratchet matrix for Ode 2.0.

Enforces the binding Anti-Cleverness Ratchet:
  1. Exhaustive `ode_hl._INTRINSICS` coverage (every intrinsic tested on x86-64 and AArch64).
  2. Explicit lowering manifest (`EXPLICIT_MULTI_INSN_OPS = {}`): every atomic vector op /
     intrinsic emits <= 1 machine instruction.
  3. Immediate uniformity (`shuf32`): uniform across all 8-bit immediates (no partial tables).
  4. Statement-order monotonicity: lowered line numbers never move backwards in straight-line code.
  5. Prover-vs-compiler isolation: prover budget settings emit identical ELF `.text` bytes.
  6. ISA table row-count ratchet (`core/x86.tab <= 119`, `arm64/arm64.tab <= 77`).
"""
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (ROOT, HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck"),
          os.path.join(ROOT, "core"), os.path.join(ROOT, "arm64"), os.path.join(ROOT, "advice")):
    if d not in sys.path:
        sys.path.insert(0, d)

import ode_audit
import ode_canon
import ode_hl
import ode_unified
import odec
import statement

STD_STORES = (os.path.join(ROOT, "std"),)


def _pack_and_verify(src_text, fn_name, target):
    with tempfile.TemporaryDirectory(prefix="ode_mat_") as td:
        src_p = Path(td) / "test.ode"
        src_p.write_text(src_text, encoding="utf-8")
        out_o = Path(td) / "out.o"
        res = ode_audit.pack_verified(
            str(src_p), str(out_o),
            fn_name=fn_name, target=target, c_abi=True, stores=STD_STORES, verifier="both",
        )
        assert res.get("verdict") == "shown", f"pack_verified failed ({target}): {res}"
        assert res["verifiers"]["odeverify"]["ok"] and res["verifiers"]["verify2"]["ok"], res
        return res


class TestHighLevelMatrix(unittest.TestCase):
    def test_01_every_intrinsic_registered_and_no_invalid_table_emission(self):
        matrix = {
            "load_u32x4": ("u32x4", "load_u32x4(src, 0)", ("x86_64", "arm64"), ""),
            "store_u32x4": ("stmt", "store_u32x4(out, 0, a)", ("x86_64", "arm64"), ""),
            "load_u32x16": ("u32x16", "load_u32x16(src, 0)", ("x86_64",), "needs(avx512)"),
            "store_u32x16": ("stmt16", "store_u32x16(out, 0, z0)", ("x86_64",), "needs(avx512)"),
            "broadcast_u32x16": ("u32x16", "broadcast_u32x16(k)", ("x86_64",), "needs(avx512)"),
            "zeros_u32x16": ("u32x16", "zeros_u32x16()", ("x86_64",), "needs(avx512)"),
            "shl32": ("u32x4", "shl32(a, 3)", ("x86_64", "arm64"), ""),
            "shr32": ("u32x4", "shr32(a, 10)", ("x86_64", "arm64"), ""),
            "u64_to_vec": ("u32x4", "u64_to_vec(k)", ("x86_64", "arm64"), ""),
            "rev32_16": ("u32x4", "rev32_16(a)", ("arm64",), ""),
            "vprord": ("u32x4", "vprord(a, 12)", ("x86_64",), "needs(avx512)"),
            "shuf32": ("u32x4", "shuf32(a, 0x39)", ("x86_64",), ""),
            "pshufb": ("u32x4", "pshufb(a, b)", ("x86_64",), ""),
            "shufps": ("u32x4", "shufps(a, b, 0x88)", ("x86_64",), ""),
            "shufi32x4": ("u32x16", "shufi32x4(z0, z0, 0x4E)", ("x86_64",), "needs(avx512)"),
            "blend32": ("u32x4", "blend32(a, b, 0x5)", ("x86_64",), ""),
            "unpacklo32": ("u32x4", "unpacklo32(a, b)", ("x86_64", "arm64"), ""),
            "unpackhi32": ("u32x4", "unpackhi32(a, b)", ("x86_64", "arm64"), ""),
            "unpacklo64": ("u32x4", "unpacklo64(a, b)", ("x86_64", "arm64"), ""),
            "unpackhi64": ("u32x4", "unpackhi64(a, b)", ("x86_64", "arm64"), ""),
            "uzp1_32": ("u32x4", "uzp1_32(a, b)", ("x86_64", "arm64"), ""),
            "uzp2_32": ("u32x4", "uzp2_32(a, b)", ("x86_64", "arm64"), ""),
            "ext4": ("u32x4", "ext4(a, b)", ("x86_64", "arm64"), ""),
            "ext8": ("u32x4", "ext8(a, b)", ("x86_64", "arm64"), ""),
            "ext12": ("u32x4", "ext12(a, b)", ("x86_64", "arm64"), ""),
            "vpaddd": ("u32x16", "vpaddd(z0, src.u32x16(i))", ("x86_64",), "needs(avx512)"),
            "prefetch_l1": ("stmt", "prefetch_l1(src, 0)", ("x86_64", "arm64"), ""),
            "prefetch_nta": ("stmt", "prefetch_nta(src, 64)", ("x86_64", "arm64"), ""),
            "stream_u32x4": ("stmt", "stream_u32x4(out, 0, a)", ("x86_64",), ""),
            "stream_u32x16": ("stmt16", "stream_u32x16(out, 0, z0)", ("x86_64",), "needs(avx512)"),
            "stream_u64x2": ("stmt_s2", "stream_u64x2(out, 0, k, k)", ("arm64",), ""),
            "stream_u32x4x2": ("stmt_v2", "stream_u32x4x2(out, 0, a, b)", ("arm64",), ""),
            "sha256h": ("in_place", "a := sha256h(a, b, b)", ("arm64",), ""),
            "sha256h2": ("in_place", "a := sha256h2(a, b, b)", ("arm64",), ""),
            "sha256su0": ("in_place", "a := sha256su0(a, b)", ("arm64",), ""),
            "sha256su1": ("in_place", "a := sha256su1(a, b, b)", ("arm64",), ""),
        }
        self.assertEqual(set(ode_hl._INTRINSICS), set(matrix))

        for intr, (kind, expr, ok_arches, extra_needs) in sorted(matrix.items()):
            for arch in ("x86_64", "arm64"):
                if kind == "u32x4":
                    body = f"let a: u32x4 = src.u32x4(0)\n    let b: u32x4 = src.u32x4(16)\n    let r: u32x4 = {expr}\n    out.u32x4(0) := r"
                elif kind == "stmt":
                    body = f"let a: u32x4 = src.u32x4(0)\n    {expr}"
                elif kind == "in_place":
                    body = f"var a: u32x4 := src.u32x4(0)\n    let b: u32x4 = src.u32x4(16)\n    {expr}\n    out.u32x4(0) := a"
                elif kind == "stmt_s2":
                    body = f"{expr}"
                elif kind == "stmt_v2":
                    body = f"let a: u32x4 = src.u32x4(0)\n    let b: u32x4 = src.u32x4(16)\n    {expr}"
                elif kind == "u32x16":
                    body = f"let z0: u32x16 = src.u32x16(0)\n    let r: u32x16 = {expr}\n    out.u32x16(0) := r"
                elif kind == "stmt16":
                    body = f"let z0: u32x16 = src.u32x16(0)\n    {expr}"
                if intr == 'vpaddd':
                    body = 'var i: u64 := 0\n    ' + body
                needs_line = f"    {extra_needs}\n" if (extra_needs and arch == "x86_64") else ""
                src = (
                    f'extern "C" fn test_intr(out: &out [u8; 64], src: &[u8; 64], k: u64)\n'
                    f"    ensures out == out\n"
                    f"{needs_line}"
                    f"{{\n    {body}\n}}\n"
                )
                if arch in ok_arches:
                    with tempfile.TemporaryDirectory() as td:
                        p = Path(td) / "t.ode"
                        p.write_text(src, encoding="utf-8")
                        parsed = ode_unified.parse_unified(src, src=str(p), c_abi_fn="test_intr", target=arch)
                        im = parsed["fns"][0]["impls"][arch]
                        self.assertFalse(im.get("hl_err"), f"{intr} on {arch} raised hl_err: {im.get('hl_err')}")
                        if kind in ('u32x4', 'u32x16'):
                            with self.subTest(intr=intr, arch=arch, width=kind):
                                inferred = src.replace(f': {kind} =', ' =')
                                view = ode_unified.parse_unified(inferred, src=str(p), c_abi_fn='test_intr', target=arch)
                                impl = view['fns'][0]['impls'][arch]
                                self.assertFalse(impl.get('hl_err'), impl.get('hl_err'))
                                self.assertEqual(impl['lines'], im['lines'])
                        r = subprocess.run(
                            [sys.executable, os.path.join(HERE, "ode_tool.py"), "advise", str(p), "--target", arch, "--asm"],
                            capture_output=True, text=True,
                        )
                        self.assertEqual(r.returncode, 0, f"{intr} on {arch} advise failed: {r.stdout}\n{r.stderr}")
                else:
                    with tempfile.TemporaryDirectory() as td:
                        p = Path(td) / "t.ode"
                        p.write_text(src, encoding="utf-8")
                        try:
                            parsed = ode_unified.parse_unified(src, src=str(p), c_abi_fn="test_intr", target=arch)
                            im = parsed["fns"][0]["impls"][arch]
                            self.assertTrue(im.get("hl_err"), f"`{intr}` on {arch} must report crisp hl_err")
                        except (ode_unified.UnifiedErr, ode_hl.HLErr):
                            pass

    def test_02_vector_shifts_and_1to1_ops_verify_both_arches(self):
        src = """\
spec fn vec_test(ws: &[u32; 8]) -> [u32; 4] {
    let x = [ws[0], ws[1], ws[2], ws[3]]
    let y = [ws[4], ws[5], ws[6], ws[7]]
    let s1 = [x[0] >> 10, x[1] >> 10, x[2] >> 10, x[3] >> 10]
    let s2 = [x[0] >>> 29, x[1] >>> 29, x[2] >>> 29, x[3] >>> 29]
    let hi = [x[2], x[3], y[2], y[3]]
    let rot = [x[1], x[2], x[3], x[0]]
    let e2 = [x[0], x[2], y[0], y[2]]
    [s1[i] ^ s2[i] ^ hi[i] ^ rot[i] ^ e2[i] for i in 0..4]
}

extern "C" fn vec_ops(out: &out [u32; 4], src: &[u32; 8])
    ensures out == vec_test(src)
{
    let x: u32x4 = src.u32x4(0)
    let y: u32x4 = src.u32x4(16)
    let s1: u32x4 = x >> 10
    let s2: u32x4 = (x << 3) | (x >> 29)
    let hi: u32x4 = unpackhi64(x, y)
    let rot: u32x4 = ext4(x, x)
    let e2: u32x4 = uzp1_32(x, y)
    out.u32x4(0) := s1 ^ s2 ^ hi ^ rot ^ e2
}
"""
        for arch in ("x86_64", "arm64"):
            typed = _pack_and_verify(src, "vec_ops", arch)
            inferred = _pack_and_verify(src.replace(': u32x4 =', ' ='), "vec_ops", arch)
            self.assertEqual(typed['binary_b32'], inferred['binary_b32'])

        src_shuf = """\
spec fn rot1(ws: &[u32; 4]) -> [u32; 4] { [ws[1], ws[2], ws[3], ws[0]] }
extern "C" fn shuf_only_x86(out: &out [u32; 4], src: &[u32; 4])
    ensures out == rot1(src)
{
    let x: u32x4 = src.u32x4(0)
    out.u32x4(0) := shuf32(x, 0x39)
}
"""
        _pack_and_verify(src_shuf, "shuf_only_x86", "x86_64")
        parsed = ode_unified.parse_unified(src_shuf, src="shuf_only_x86.ode", c_abi_fn="shuf_only_x86", target="arm64")
        self.assertTrue(parsed["fns"][0]["impls"]["arm64"].get("hl_err"))

    def test_byte_shuffle(self):
        from elf_fixture import rebound
        # Supply the selector bytes, even for a rotation by zero. Bits
        # 4..6 can vary independently without affecting a selection.
        for shift in range(4):
            for padding in (0, 0x70):
                with self.subTest(shift=shift, padding=padding), tempfile.TemporaryDirectory() as td:
                    mask = bytes(4*(j//4) + (j+shift)%4 + (padding & (j*16))
                                 for j in range(16))
                    words = ', '.join(hex(int.from_bytes(mask[i:i+4],'little')) for i in range(0,16,4))
                    expr = 'src[i]' if not shift else f'src[i] >>> {shift*8}'
                    source = f'''use vec = "iezlfxtua3vrjr4qolftf352l5tib24uzusoykw5cwe4aqjgujqa"
extern "C" fn rotate(out: &out [u32; 4], src: &[u32; 4])
    ensures out == [{expr} for i in 0..4]
    stack(0)
{{
    let v = src.u32x4(0)
    let picks = vec.const_u32x4({words})
    out.u32x4(0) := pshufb(v, picks)
}}
'''
                    path, obj = Path(td)/'rotate.ode', Path(td)/'rotate.o'
                    path.write_text(source)
                    r = ode_audit.pack_verified(str(path), str(obj), fn_name='rotate', target='x86_64',
                                                c_abi=True, stores=STD_STORES, verifier='both')
                    self.assertEqual(r['verdict'], 'shown')
                    blob = obj.read_bytes()
                    self.assertEqual(blob.count(mask[:8]), 1)
                    false = ode_canon.canonicalize_ode(source.replace(expr, 'src[0]'), 'rotate',
                                                       target='x86_64', src=str(path), stores=STD_STORES)
                    for wrong, order in [(rebound(blob, r['symbol'], false), false['contract_id']),
                                         (blob.replace(mask[:8], bytes([mask[0]^4])+mask[1:8]), r['contract_b32']),
                                         (blob.replace(mask[:8], bytes([mask[0]|128])+mask[1:8]), r['contract_b32'])]:
                        obj.write_bytes(wrong)
                        check = ode_audit.audit_binary(str(obj),expect_contract=order,verifier='both')
                        for key in ('odeverify','verify2'):
                            self.assertTrue(r['verifiers'][key]['ok'])
                            self.assertFalse(check['verifiers'][key]['ok'])

    def test_byte_copy_uses_the_promised_slice(self):
        from elf_fixture import rebound
        for arch in ('x86_64', 'arm64'):
            for offset, promise in [(0, 'src'), (16, 'src[16..32]')]:
                with self.subTest(arch=arch, promise=promise), tempfile.TemporaryDirectory() as td:
                    source = f'''extern "C" fn copy(out: &out [u8; 16], src: &[u8; {16+offset}], other: &[u8; 16])
    ensures out == {promise}
    stack(0)
{{
    out.u32x4(0) := src.u32x4({offset})
}}
'''
                    path, obj = Path(td)/'copy.ode', Path(td)/'copy.o'
                    path.write_text(source)
                    r = ode_audit.pack_verified(str(path), str(obj), fn_name='copy', target=arch,
                                                c_abi=True, verifier='both')
                    self.assertEqual(r['verdict'], 'shown')
                    exact = obj.read_bytes()
                    bad = ['other', 'src[0..12]']
                    if offset:
                        bad.extend(['src[0..16]', 'src[1..17]', 'src[12..28]'])
                    for expr in bad:
                        claim = source.replace('== '+promise, '== '+expr)
                        wrong = ode_canon.canonicalize_ode(claim, 'copy', target=arch)
                        obj.write_bytes(rebound(exact, r['symbol'], wrong))
                        result = ode_audit.audit_binary(str(obj),expect_contract=wrong['contract_id'],verifier='both')
                        for name in ('odeverify','verify2'):
                            self.assertTrue(r['verifiers'][name]['ok'])
                            self.assertFalse(result['verifiers'][name]['ok'], expr)

    def test_nested_vector_operands(self):
        # First the destination holds a source on the left, then on the
        # right. Nested unpacking still has two temporary registers.
        for first, second, expected in [
            ('v ^ src.u32x4(16)', 'unpacklo64(src.u32x4(32), src.u32x4(48))',
             'src[0] ^ src[4], src[1] ^ src[5], src[8], src[9]'),
            ('src.u32x4(16) ^ src.u32x4(32)', 'v ^ src.u32x4(48)',
             'src[4] ^ src[8], src[5] ^ src[9], src[0] ^ src[12], src[1] ^ src[13]'),
        ]:
            source = f'''spec fn picks(src: &[u32; 16]) -> [u32; 4] {{ [{expected}] }}
extern "C" fn nested(out: &out [u32; 4], src: &[u32; 16])
    ensures out == picks(src)
    stack(0)
{{
    var v: u32x4 := src.u32x4(0)
    v := unpacklo64({first}, {second})
    out.u32x4(0) := v
}}
'''
            for arch in ('x86_64','arm64'):
                with self.subTest(arch=arch,first=first):
                    _pack_and_verify(source, 'nested', arch)
                    code = odec.source(source, '<operands>', target=arch)[3][0][2]
                    loads = [op for op in code if op.startswith(('vmovdqu ', 'ldr ')) and ', [' in op]
                    self.assertEqual(len(loads), 4)
                    for offset, op in zip((16,32,48),loads[1:]):
                        self.assertIn(str(offset), op)

    def test_shuffle_operands(self):
        def code(expr, width='u32x4', arch='x86_64'):
            s = f'''fn copy(out: &out [u8; 64], src: &[u8; 64])
    ensures out == src
{{
    let a = src.{width}(0)
    let b = src.u32x4(16)
    out.{width}(0) := {expr}
}}
'''
            return odec.source(s, '<shuffle>', target=arch)[3][0][2]
        for expr in ('pshufb(a)', 'pshufb(a,b,0)', 'shufps(a,b)', 'shufps(a,b,a)', 'blend32(a,b)',
                     'blend32(a,b,256)', 'shuf32(a,256)', 'shuf32(a,b)', 'shufi32x4(a)', 'shufi32x4(a,a,b)'):
            with self.subTest(expr=expr), self.assertRaisesRegex(
                    (ode_unified.UnifiedErr, ode_hl.HLErr, SystemExit), expr.split('(')[0]):
                code(expr, 'u32x16' if expr.startswith('shufi32x4') else 'u32x4')
        for name in ('uzp1_32','uzp2_32','ext4','ext8','ext12','unpacklo32','unpackhi32','unpacklo64','unpackhi64'):
            for arch in ('x86_64','arm64'):
                for args in ('a','a,b,a'):
                    with self.subTest(name=name,arch=arch,args=args), self.assertRaisesRegex(
                            (ode_unified.UnifiedErr, ode_hl.HLErr, SystemExit), name):
                        code(f'{name}({args})',arch=arch)
        for width, arch, why in [('u32x16', 'x86_64', 'u32x4'), ('u32x4', 'arm64', 'x86')]:
            with self.subTest(arch=arch), self.assertRaisesRegex(
                    (ode_unified.UnifiedErr, ode_hl.HLErr, SystemExit), why):
                code('pshufb(a,b)', width, arch)
        lines = code('pshufb(a,b)')
        self.assertEqual(sum(op.startswith('vpshufb ') for op in lines), 1)

    def test_all_zmm_registers_and_scratch(self):
        def columns(count, middle=''):
            size = count * 64
            loads = ''.join(f'    let a{i} = src.u32x16({i * 64})\n' for i in range(count))
            stores = ''.join(f'    dst.u32x16({i * 64}) := a{i}\n' for i in range(count))
            return f'''extern "C" fn copy(dst: &out [u8; {size}], src: &[u8; {size}])
    ensures dst == bytes_of(words(src))
    needs(avx512)
    stack(0)
{{
{loads}{middle}{stores}}}
'''

        def instructions(program):
            return odec.source(program, '<columns>', target='x86_64')[3][0][2]

        for n in (29, 30, 31, 32):
            with self.subTest(live=n):
                program = columns(n)
                code = instructions(program)
                self.assertEqual([i.split()[0] for i in code], ['vmovdqu32'] * (2*n) + ['vzeroupper', 'ret'])
                self.assertEqual(len(set(re.findall(r'zmm\d+', ' '.join(code)))), n)
                _pack_and_verify(program, 'copy', 'x86_64')

        # A temporary before the first load or after the last use does
        # not compete with the 32 registers needed in the middle.
        for width, size in [('u32x4', 2064), ('u32x16', 2112)]:
            base = columns(32).replace('[u8; 2048]', f'[u8; {size}]')
            use = f'    dst.{width}(2048) := src.{width}(2048)\n'
            for before in (True, False):
                where = '    let a0' if before else '}\n'
                program = base.replace(where, use + where)
                with self.subTest(width=width, before=before):
                    code = instructions(program)
                    self.assertEqual(len(code), 68)
                    _pack_and_verify(program, 'copy', 'x86_64')

        # A scratch write to xmm15 would also overwrite a live zmm15.
        # Exercise both widths with just one scratch register left.
        for width in ('u32x4', 'u32x16'):
            write = f'    dst.{width}(0) := src.{width}(0)\n'
            code = instructions(columns(31, write))
            self.assertIn('xmm0' if width == 'u32x4' else 'zmm0', code[31])
            for n, stmt in [(32, write), (31, write.replace('\n', f' ^ src.{width}(64)\n')),
                            (32, f'    frame let v: {width} = src.{width}(0)\n')]:
                with self.subTest(live=n, stmt=stmt), self.assertRaisesRegex(
                        (ode_unified.UnifiedErr, ode_hl.HLErr, SystemExit), 'scratch register'):
                    instructions(columns(n, stmt))
        with self.assertRaisesRegex((ode_unified.UnifiedErr, ode_hl.HLErr, SystemExit), '32 eligible registers'):
            instructions(columns(33))

    def test_indexed_vector_add_is_one_instruction(self):
        program = '''spec fn add(src: &[u32; 48]) -> [u32; 16] {
    [src[i] +% src[i + 32] for i in 0..16]
}
extern "C" fn f(dst: &out [u32; 16], src: &[u32; 48])
    ensures dst == add(src)
    needs(avx512)
    stack(0)
{
    var i: u64 := 64
    let a = src.u32x16(0)
    let r = vpaddd(a, src.u32x16(i + 64))
    dst.u32x16(0) := r
}
'''
        def instructions(src):
            return odec.source(src, '<indexed>', target='x86_64')[3][0][2]

        code = instructions(program)
        self.assertEqual([x.split()[0] for x in code],
                         ['mov', 'vmovdqu32', 'vpaddd', 'vmovdqu32', 'vzeroupper', 'ret'])
        self.assertRegex(code[2], r'\[rsi \+ r\w+ \+ 64\]')
        _pack_and_verify(program, 'f', 'x86_64')
        backward = program.replace(':= 64', ':= 192').replace('i + 64', 'i - 64')
        self.assertIn(' - 64]', instructions(backward)[2])
        _pack_and_verify(backward, 'f', 'x86_64')

        # The indexed add imposes no extra alignment on its buffer.
        frame = program.replace('    let r = vpaddd(a, src.u32x16(i + 64))', '''    var t: align(8) [u8; 128]
    t.u32x16(64) := src.u32x16(128)
    let r = vpaddd(a, t.u32x16(i))''')
        for align, size in [(8, 128), (16, 136)]:
            with self.subTest(align=align):
                local = frame.replace('stack(0)', f'stack({size})').replace('align(8)', f'align({align})')
                code = instructions(local)
                self.assertEqual(code[0], f'sub rsp, {size}')
                self.assertTrue(any(x.startswith('vpaddd ') and '[rsp + ' in x for x in code))
                _pack_and_verify(local, 'f', 'x86_64')
        with self.assertRaisesRegex((ode_unified.UnifiedErr, ode_hl.HLErr, SystemExit), 'kept out of the trace'):
            instructions(program.replace('i + 64', 'a'))
        for wrong in ['a', 'i, src.u32x16(i)', 'a, a', 'a, src.u32x4(i)', 'a, src.u32x16(zeros_u32x16())',
                      'a, src.u32x16(64)', 'a, src.u32x16(i + i)', 'a, src.u32x16(i + 2147483648)',
                      'a, a.u32x16(i)', 'a ^ a, src.u32x16(i)']:
            with self.subTest(wrong=wrong), self.assertRaisesRegex(
                    (ode_unified.UnifiedErr, ode_hl.HLErr, SystemExit), 'vpaddd'):
                instructions(program.replace('a, src.u32x16(i + 64)', wrong))

    def test_frame_buffer_alignment_has_to_follow_from_the_abi(self):
        for arch in ('x86_64', 'arm64'):
            for align in (1, 2, 4, 8, 16, 3, 24, 32, 64):
                src = f'''fn f() -> u64 ensures result == 0 {{
    var tmp: [u8; 64] align({align})
    tmp[0] := 0
    return 0
}}
'''
                with self.subTest(arch=arch, align=align):
                    if 16 % align == 0:
                        odec.source(src, '<buffer>', target=arch)
                    else:
                        with self.assertRaisesRegex((ode_unified.UnifiedErr, ode_hl.HLErr, SystemExit),
                                                    'tmp.*alignment.*16'):
                            odec.source(src, '<buffer>', target=arch)

    def test_load_width_is_chosen_at_the_source(self):
        for arch, width, wrong in [('arm64', 'u32x4', 'u32x16'), ('x86_64', 'u32x4', 'u32x16'),
                                   ('x86_64', 'u32x16', 'u32x4')]:
            for expr in (f'src.{wrong}(0)', f'load_{wrong}(src, 0)', 'src.u32(0)', 'src[0]'):
                with self.subTest(arch=arch, width=width, expr=expr):
                    src = f'''extern "C" fn f(out: &out [u8; 64], src: &[u8; 64])
    ensures out == out
{{
    let x: {width} = {expr}
    out.{width}(0) := x
}}
'''
                    with self.assertRaisesRegex((ode_unified.UnifiedErr, ode_hl.HLErr, SystemExit), 'width mismatch'):
                        odec.source(src, '<width>', target=arch)
        for ty, expr, why in [('u32x4', 'zeros_u32x16()', 'width mismatch'),
                              ('u64', 'shufps(src, src, 1)', 'vector where a scalar'),
                              ('u32x4', 'load_u32x4(src)', 'byte offset')]:
            with self.subTest(ty=ty, expr=expr), self.assertRaisesRegex(
                    (ode_unified.UnifiedErr, ode_hl.HLErr, SystemExit), why):
                odec.source(f'fn f(src: &[u8; 64]) -> u64 ensures result == 0 {{\n'
                            f'    let x: {ty} = {expr}\n    return 0\n}}', '<width>', target='x86_64')

    def test_03_error_hints_never_recommend_nonexistent_intrinsics(self):
        hl_txt = "\n".join(
            (Path(HERE) / fn).read_text(encoding="utf-8")
            for fn in ("hl_ast.py", "hl_place.py", "hl_alloc.py", "ode_hl.py", "ode2_lower.py")
        )
        mentioned = set(re.findall(r"`(u32x(?:4|16)\.[a-z_]+)`", hl_txt))
        missing = mentioned - set(ode_hl._INTRINSICS)
        self.assertEqual(missing, set(), f"HL compiler error hints mention nonexistent intrinsics: {sorted(missing)}")

    def test_04_anti_cleverness_lowering_manifest_and_ratchets(self):
        """Binding Anti-Cleverness Ratchet:
          1. Every atomic vector op / intrinsic emits <= 1 machine instruction (EXPLICIT_MULTI_INSN_OPS = {}).
          2. `shuf32` immediate uniformity across all 8-bit immediates.
          3. Statement-order monotonicity in straight-line code.
          4. Prover-vs-compiler isolation: prover query limits emit identical ELF bytes.
          5. ISA table row-count ratchet (`core/x86.tab <= 119`, `arm64/arm64.tab <= 77`)."""
        # BINDING RULE: never add an entry here without explicit approval!
        EXPLICIT_MULTI_INSN_OPS = {}

        vec_probes = [
            ("add", "x +% y", ("x86_64", "arm64")),
            ("xor", "x ^ y", ("x86_64", "arm64")),
            ("and", "x & y", ("x86_64", "arm64")),
            ("or", "x | y", ("x86_64", "arm64")),
            ("shr", "x >> 10", ("x86_64", "arm64")),
            ("shl", "x << 3", ("x86_64", "arm64")),
            ("shl32", "shl32(x, 3)", ("x86_64", "arm64")),
            ("shr32", "shr32(x, 10)", ("x86_64", "arm64")),
            ("u64_to_vec", "u64_to_vec(w0)", ("x86_64", "arm64")),
            ("rev32_16", "rev32_16(x)", ("arm64",)),
            ("vprord", "vprord(x, 12)", ("x86_64",)),
            ("unpacklo32", "unpacklo32(x, y)", ("x86_64", "arm64")),
            ("unpackhi32", "unpackhi32(x, y)", ("x86_64", "arm64")),
            ("unpacklo64", "unpacklo64(x, y)", ("x86_64", "arm64")),
            ("unpackhi64", "unpackhi64(x, y)", ("x86_64", "arm64")),
            ("uzp1_32", "uzp1_32(x, y)", ("x86_64", "arm64")),
            ("uzp2_32", "uzp2_32(x, y)", ("x86_64", "arm64")),
            ("ext4", "ext4(x, y)", ("x86_64", "arm64")),
            ("ext8", "ext8(x, y)", ("x86_64", "arm64")),
            ("ext12", "ext12(x, y)", ("x86_64", "arm64")),
            ("shuf32", "shuf32(x, 0x39)", ("x86_64",)),
            ("pshufb", "pshufb(x, y)", ("x86_64",)),
            ("shufps", "shufps(x, y, 0x88)", ("x86_64",)),
            ("blend32", "blend32(x, y, 0x5)", ("x86_64",)),
        ]
        for op_name, expr, arches in vec_probes:
            src = (
                'extern "C" fn p(out: &out [u8; 64], inp: &[u8; 64], w0: u64, w1: u64)\n'
                "    ensures out == out\n"
                "{\n"
                "    let x: u32x4 = inp.u32x4(0)\n"
                "    let y: u32x4 = inp.u32x4(16)\n"
                f"    let r: u32x4 = {expr}\n"
                "    out.u32x4(0) := r\n"
                "}\n"
            )
            for arch in arches:
                _, _, _, fns = odec.source(src, "<manifest>", target=arch)
                ins = [x for x in fns[0][2] if x not in ("ret", "vzeroupper") and not x.endswith(":")]
                body_ins = ins[2:-1]
                max_allowed = EXPLICIT_MULTI_INSN_OPS.get(op_name, {}).get(arch, 1)
                self.assertLessEqual(
                    len(body_ins), max_allowed,
                    f"Anti-cleverness ratchet FAILED: `{op_name}` on {arch} emitted {len(body_ins)} insns "
                    f"(allowed <= {max_allowed}): {body_ins}",
                )

        in_place_probes = [
            ("sha256h", "x := sha256h(x, y, y)"), ("sha256h2", "x := sha256h2(x, y, y)"),
            ("sha256su0", "x := sha256su0(x, y)"), ("sha256su1", "x := sha256su1(x, y, y)"),
        ]
        self.assertEqual({nm for nm, _ in in_place_probes}, set(ode_hl._IN_PLACE_VEC4))
        for op_name, stmt in in_place_probes:
            src = (
                'extern "C" fn p(out: &out [u8; 64], inp: &[u8; 64])\n'
                "    ensures out == out\n"
                "{\n"
                "    for arm64 {\n"
                "        var x: u32x4 := inp.u32x4(0)\n"
                "        let y: u32x4 = inp.u32x4(16)\n"
                f"        {stmt}\n"
                "        out.u32x4(0) := x\n"
                "    }\n"
                "}\n"
            )
            _, _, _, fns = odec.source(src, "<manifest>", target="arm64")
            ins = [x for x in fns[0][2] if x != "ret" and not x.endswith(":")]
            self.assertEqual([i.split()[0] for i in ins], ["ldr", "ldr", op_name, "str"], f"`{op_name}`: {ins}")

        # 2. Immediate uniformity for `shuf32`
        for imm in (0x00, 0x06, 0x39, 0x4E, 0x55, 0x93, 0xAA, 0xE4, 0xFF):
            src_s = (
                'extern "C" fn s(out: &out [u8; 16], inp: &[u8; 16])\n'
                "    ensures out == out\n"
                f"{{\n    let x: u32x4 = inp.u32x4(0)\n    out.u32x4(0) := shuf32(x, {imm})\n}}\n"
            )
            _, _, _, fx = odec.source(src_s, "<shuf>", target="x86_64")
            body_x = [x for x in fx[0][2] if x not in ("ret", "vzeroupper") and not x.endswith(":")][1:-1]
            self.assertEqual(len(body_x), 1, f"shuf32({imm}) on x86_64 should emit 1 insn, got {body_x}")
            parsed_a = ode_unified.parse_unified(src_s, src="<shuf>", c_abi_fn="s", target="arm64")
            self.assertTrue(
                parsed_a["fns"][0]["impls"]["arm64"].get("hl_err"),
                f"shuf32({imm}) on arm64 must be refused uniformly",
            )

        # 3. Statement-order monotonicity in straight-line code
        src_mono = """\
extern "C" fn mono(a: trace u64<0..=1000>, b: trace u64<0..=1000>, c: trace u64<0..=1000>) -> trace u64
    ensures result == a + b + c + a
{
    let x = a + b
    let y = x + c
    let z = y + a
    return z
}
"""
        for arch in ("x86_64", "arm64"):
            parsed_m = ode_unified.parse_unified(src_mono, src="<mono>", c_abi_fn="mono", target=arch)
            ln_map = parsed_m["fns"][0]["impls"][arch]["hl_meta"].get("line_map") or []
            body_lns = [ln for ln in ln_map if ln > 0]
            self.assertEqual(body_lns, sorted(body_lns), f"Statement-order monotonicity violated on {arch}: {body_lns}")

        # 4. Prover-vs-compiler isolation: prover query-limit env settings produce identical ELF bytes
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "iso.ode"
            p.write_text(src_mono, encoding="utf-8")
            for arch in ("x86_64", "arm64"):
                o_a, o_b = (Path(td) / f"{key}_{arch}.o" for key in ("a", "b"))
                for churn, oo in (("20", o_a), ("2500", o_b)):
                    env_c = dict(os.environ, ODE_PROVE_MAX_CHURN=churn)
                    r = subprocess.run(
                        [sys.executable, os.path.join(HERE, "ode_tool.py"), "pack", str(p),
                         "--fn", "mono", "--target", arch, "--c-abi",
                         "--out", str(oo)],
                        capture_output=True, text=True, env=env_c,
                    )
                    self.assertEqual(r.returncode, 0, f"pack churn={churn}/{arch} failed: {r.stdout}\n{r.stderr}")
                self.assertEqual(o_a.read_bytes(), o_b.read_bytes(), f"Prover budget changed ELF bytes on {arch}!")

        # 5. ISA table row-count ratchet
        x86_rows = [l for l in Path(ROOT, "core/x86.tab").read_text(encoding="utf-8").splitlines()
                    if "|" in l and not l.lstrip().startswith("#")]
        arm_rows = [l for l in Path(ROOT, "arm64/arm64.tab").read_text(encoding="utf-8").splitlines()
                    if "|" in l and not l.lstrip().startswith("#")]
        self.assertLessEqual(len(x86_rows), 119, f"core/x86.tab grew silently ({len(x86_rows)} > 119 rows)")
        self.assertLessEqual(len(arm_rows), 77, f"arm64/arm64.tab grew silently ({len(arm_rows)} > 77 rows)")

    def test_05_word_buffer_reference_modes_and_out_read_refusal(self):
        """Word-mode `&out [u32; N]` emits `out`, `&mut [u32; N]` emits `inout`, missing
        output clauses and byte-mode `&mut` are refused, and an object that reads `&out`
        before overwriting it is refused by both verifiers on both architectures."""
        spec_def = "spec fn id4(ws: &[u32; 4]) -> [u32; 4] { [ws[0], ws[1], ws[2], ws[3]] }\n"
        src_clean = spec_def + """\
extern "C" fn copy4(out: &out [u32; 4], src: &[u32; 4])
    ensures out == id4(src)
{
    let x: u32x4 = src.u32x4(0)
    out.u32x4(0) := x
}
"""
        src_sneaky = spec_def + """\
extern "C" fn sneaky4(out: &mut [u32; 4], src: &[u32; 4])
    ensures out == id4(src)
{
    let _peek: u32x4 = out.u32x4(0)
    let x: u32x4 = src.u32x4(0)
    out.u32x4(0) := x
}
"""
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory(prefix="ode_out_") as td:
                clean_src, sneaky_src, clean_o, sneaky_o, forged_o = (
                    Path(td) / n for n in ("clean.ode", "sneaky.ode", "clean.o", "sneaky.o", "forged.o")
                )
                clean_src.write_text(src_clean, encoding="utf-8")
                sneaky_src.write_text(src_sneaky, encoding="utf-8")

                r_clean = ode_audit.pack_verified(
                    str(clean_src), str(clean_o),
                    fn_name="copy4", target=arch, c_abi=True, stores=STD_STORES, verifier="both",
                )
                self.assertEqual(r_clean["verdict"], "shown", r_clean)
                out_cid = r_clean["contract_b32"]
                out_sym = r_clean["symbol"]
                out_ocl = r_clean["canonical_ocl"]

                # Verify the exact statement lines emitted for `&out` vs `&mut`.
                out_stmt = statement.statement(ode_canon.bind_symbol(out_ocl, out_sym), [(str(clean_o), out_sym)])
                self.assertEqual(
                    [l for l in out_stmt if l.startswith("arg ")],
                    ["arg a0 out 16", "arg a1 fixed 16"],
                )

                r_sneaky = ode_audit.pack_verified(
                    str(sneaky_src), str(sneaky_o),
                    fn_name="sneaky4", target=arch, c_abi=True, stores=STD_STORES, verifier="both",
                )
                self.assertEqual(r_sneaky["verdict"], "shown", r_sneaky)
                mut_sym = r_sneaky["symbol"]
                self.assertNotEqual(r_sneaky["contract_b32"], out_cid)
                mut_stmt = statement.statement(
                    ode_canon.bind_symbol(r_sneaky["canonical_ocl"], mut_sym), [(str(sneaky_o), mut_sym)],
                )
                self.assertEqual(
                    [l for l in mut_stmt if l.startswith("arg ")],
                    ["arg a0 inout 16", "arg a1 fixed 16"],
                )

                # Attach the `&out` contract to the sneaky object's machine code, which reads `a0`
                # before overwriting it (while still writing the exact right output words).
                elf_tgt = "arm64" if arch == "arm64" else "x86-64"
                merged = ode_audit.merge_elf_objects(
                    [sneaky_o.read_bytes()], elf_tgt, {mut_sym: out_sym}, out_sym,
                    embedded_ocl_bytes=out_ocl.encode("utf-8"),
                )
                forged = ode_audit.append_elf_section(merged, ode_audit.PROOF_SECTION, f"for {out_sym}\n".encode("utf-8"))
                forged_o.write_bytes(forged)
                bad = ode_audit.audit_binary(str(forged_o), expect_contract=out_cid, verifier="both")
                self.assertEqual(bad["verdict"], "refused", bad)
                vmap = bad.get("verifiers") or {}
                self.assertEqual(set(vmap), {"odeverify", "verify2"}, bad)
                for vname, vres in vmap.items():
                    self.assertFalse(vres["ok"], f"{vname} accepted illegal read of &out on {arch}: {vres}")
                    self.assertIn("only to write", vres["output"], f"{vname} refused for wrong reason on {arch}: {vres}")

        # Missing output clauses must stop loudly instead of silently changing permissions,
        # while byte-mode `&mut [u8; N]` emits `inout` with `hidden` by default unless marked `trace`.
        for bad_ocl, want in (
            ("contract (a0: &out [u8; 8]) -> u64 {\n    ensures result == 0\n    stack(0)\n}\n", "`&out` parameter `a0`"),
            ("contract (a0: &mut [u8; 8]) -> u64 {\n    ensures result == 0\n    stack(0)\n}\n", "`&mut` parameter `a0`"),
            ("contract (a0: &out [u32; 4]) -> u64 {\n    ensures result == 0\n    stack(0)\n}\n", "`&out` parameter `a0`"),
            ("contract (a0: &mut [u32; 4]) -> u64 {\n    ensures result == 0\n    stack(0)\n}\n", "`&mut` parameter `a0`"),
        ):
            with self.subTest(bad_ocl=want):
                sp = statement.ode.Spec(ode_canon.bind_symbol(bad_ocl, "f"))
                with self.assertRaises(SystemExit) as cm:
                    statement.contract_lines(sp.contracts["f"], "f", {}, sp.consts, sp.layouts, is_arm64=False)
                self.assertIn(want, str(cm.exception))
        sp_mut_priv = statement.ode.Spec(ode_canon.bind_symbol(
            "contract (a0: &mut [u8; 8]) {\n    ensures a0 == old(a0) with [0: 1]\n    stack(0)\n}\n", "f"
        ))
        lines_priv = statement.contract_lines(sp_mut_priv.contracts["f"], "f", {}, sp_mut_priv.consts, sp_mut_priv.layouts, is_arm64=False)
        self.assertIn("arg a0 inout 8", lines_priv)
        self.assertIn("hidden a0", lines_priv)
        sp_mut_tr = statement.ode.Spec(ode_canon.bind_symbol(
            "contract (a0: &mut [trace u8; 8]) {\n    ensures a0 == old(a0) with [0: 1]\n    stack(0)\n}\n", "f"
        ))
        lines_tr = statement.contract_lines(sp_mut_tr.contracts["f"], "f", {}, sp_mut_tr.consts, sp_mut_tr.layouts, is_arm64=False)
        self.assertIn("arg a0 inout 8", lines_tr)
        self.assertNotIn("hidden a0", lines_tr)

    def test_06_pure_function_syscall_refusal(self):
        """ISA tables decode `syscall` (x86-64 `0F 05`) and `svc #0` (AArch64 `01 00 00 D4`),
        and both pure verifiers refuse any pure function containing a system call."""
        import importlib.util

        spec_x = importlib.util.spec_from_file_location("ode_x86_asm", Path(ROOT, "core/asm.py"))
        x86_asm = importlib.util.module_from_spec(spec_x)
        spec_x.loader.exec_module(x86_asm)
        spec_a = importlib.util.spec_from_file_location("ode_arm64_asm", Path(ROOT, "arm64/asm.py"))
        arm64_asm = importlib.util.module_from_spec(spec_a)
        spec_a.loader.exec_module(arm64_asm)

        src_zero = 'extern "C" fn zero() -> u64\n    ensures result == 0\n{\n    return 0\n}\n'
        for arch, ins in (
            ("x86_64", ["xor eax, eax", "syscall", "ret"]),
            ("arm64", ["mov x0, 0", "svc #0", "ret"]),
        ):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory(prefix="ode_sys_") as td:
                src_p, ok_o, bad_o = Path(td) / "z.ode", Path(td) / "ok.o", Path(td) / "bad.o"
                src_p.write_text(src_zero, encoding="utf-8")
                r_ok = ode_audit.pack_verified(
                    str(src_p), str(ok_o),
                    fn_name="zero", target=arch, c_abi=True, stores=STD_STORES, verifier="both",
                )
                self.assertEqual(r_ok["verdict"], "shown", r_ok)
                sym = r_ok["symbol"]
                cid = r_ok["contract_b32"]
                ocl_bytes = r_ok["canonical_ocl"].encode("utf-8")
                obj = x86_asm.build_elf(sym, sym, ins, [], []) if arch == "x86_64" else arm64_asm.build_elf(sym, sym, ins, [], [])
                elf_tgt = "arm64" if arch == "arm64" else "x86-64"
                merged = ode_audit.merge_elf_objects([obj], elf_tgt, {sym: sym}, sym, embedded_ocl_bytes=ocl_bytes)
                forged = ode_audit.append_elf_section(merged, ode_audit.PROOF_SECTION, f"for {sym}\n".encode("utf-8"))
                bad_o.write_bytes(forged)

                bad = ode_audit.audit_binary(str(bad_o), expect_contract=cid, verifier="both")
                self.assertEqual(bad["verdict"], "refused", bad)
                vmap = bad.get("verifiers") or {}
                self.assertEqual(set(vmap), {"odeverify", "verify2"}, bad)
                for vname, vres in vmap.items():
                    self.assertFalse(vres["ok"], f"{vname} accepted syscall in pure function on {arch}: {vres}")
                    self.assertIn("system calls are not allowed", vres["output"], f"{vname} wrong refusal on {arch}: {vres}")


if __name__ == "__main__":
    unittest.main()
