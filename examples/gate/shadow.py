"""Differential native shadow runner for Carol's proof-carrying ELF64 delivery gate.

    python3 -I -B examples/gate/shadow.py elf_gate_x86.o b32_verdict_x86.o b3_stream_x86.a [extra.o ...]

Links the three proof-carrying x86-64 machine-code components (ELF64 structural
gate, 5-member streaming Merkle-tree BLAKE3-256 library, and RFC 4648 base-32
verdict formatter) into a shared object, runs them on real verified ELF64
objects and 39 adversarial mutation controls, and checks exact agreement with
Python's `ode_audit.parse_elf64`, `ode_audit.audit_binary`, and
`ode_canon.blake3_b32`.
"""
import argparse
import ctypes
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / 'lang')]
import ode_audit
import ode_canon

ELF_GATE_SYM = 'ode_tcktw2vmviwdeej3uowl4kcqj6mdloikk3yjadugnezyycmjrymq'
B32_VERDICT_SYM = 'ode_kijqa4vqvephux4k6ajxyu5n63aap6tq7az35r47tfxopoowyfzq'
B3_INIT_SYM = 'ode_5zk63emzv474v5notycvyf44f4k2lctbq3ygenweiordz2atkyzq'
B3_CARRIED_SYM = 'ode_2gcfjgcdzbt5wbz4inxcrqy4bnc2pjnzh2lmdmb6ztvwqzbwsiba'
B3_STORE_SYM = 'ode_xait43hl6mrb7dkex7axqrfqp2evmf25h5tfy6at2h4dolk7xevq'
B3_FINISH_SYM = 'ode_x4aifa4kqehjieietbbrymmypoplvh27ntbawbcvq732gqprt4ja'

EM_X86_64 = 62
EM_AARCH64 = 183


class NativeGate:
    """Thin ctypes wrapper around the linked proof-carrying gate shared object."""

    def __init__(self, elf_gate_o, b32_verdict_o, b3_stream_a, tmpdir):
        members = []
        ar_path = Path(b3_stream_a).resolve()
        if ar_path.suffix == '.a':
            ar_dir = Path(tmpdir) / 'b3_members'
            ar_dir.mkdir()
            subprocess.run(['ar', 'x', str(ar_path)], cwd=ar_dir, check=True)
            members = sorted(str(p) for p in ar_dir.glob('*.o'))
            if not members:
                raise ValueError(f'no .o members extracted from {ar_path}')
        else:
            members = [str(ar_path)]
        self.stream_members = members
        so = Path(tmpdir) / 'gate.so'
        cmd = ['ld', '-shared', '-z', 'noexecstack', '-o', str(so),
               str(Path(elf_gate_o).resolve()),
               str(Path(b32_verdict_o).resolve()),
               *members]
        subprocess.run(cmd, check=True)
        lib = ctypes.CDLL(str(so))
        self._elf = getattr(lib, ELF_GATE_SYM)
        self._elf.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint64, ctypes.c_char_p]
        self._elf.restype = None
        self._verdict = getattr(lib, B32_VERDICT_SYM)
        self._verdict.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p]
        self._verdict.restype = None
        self._b3_init = getattr(lib, B3_INIT_SYM)
        self._b3_init.argtypes = [ctypes.c_char_p]
        self._b3_init.restype = None
        self._b3_carried = getattr(lib, B3_CARRIED_SYM)
        self._b3_carried.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint64]
        self._b3_carried.restype = None
        self._b3_store = getattr(lib, B3_STORE_SYM)
        self._b3_store.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint64]
        self._b3_store.restype = None
        self._b3_finish = getattr(lib, B3_FINISH_SYM)
        self._b3_finish.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint64, ctypes.c_uint64]
        self._b3_finish.restype = None

    def blake3_256(self, data: bytes) -> bytes:
        st_a = ctypes.create_string_buffer(1728)
        st_b = ctypes.create_string_buffer(1728)
        cv = ctypes.create_string_buffer(32)
        dig = ctypes.create_string_buffer(32)
        self._b3_init(st_a)
        pos = 0
        n_chunks = 0
        n = len(data)
        while pos + 1024 < n:
            chunk = ctypes.create_string_buffer(data[pos:pos + 1024], 1024)
            self._b3_carried(cv, st_a, chunk, n_chunks)
            self._b3_store(st_b, st_a, cv, n_chunks)
            st_a, st_b = st_b, st_a
            pos += 1024
            n_chunks += 1
        tail = data[pos:n]
        tail_buf = ctypes.create_string_buffer(tail, max(1, len(tail)))
        self._b3_finish(dig, st_a, tail_buf, len(tail), n_chunks)
        return dig.raw

    def check(self, elf_bytes: bytes, want_cid: str) -> tuple[bytes, bytes, bytes]:
        if len(want_cid) != 52:
            raise ValueError('want_cid must be 52 ASCII bytes')
        want_buf = ctypes.create_string_buffer(want_cid.encode('ascii'), 52)
        hdr = ctypes.create_string_buffer(24)
        elf_buf = ctypes.create_string_buffer(elf_bytes, max(1, len(elf_bytes)))
        self._elf(hdr, elf_buf, len(elf_bytes), want_buf)
        hdr_raw = hdr.raw
        if hdr_raw[0] == 1:
            ocl_off, ocl_sz = struct.unpack_from('<QQ', hdr_raw, 8)
            ocl_slice = elf_bytes[ocl_off:ocl_off + ocl_sz]
        else:
            ocl_slice = b''
        dig = self.blake3_256(ocl_slice)
        out = ctypes.create_string_buffer(2)
        self._verdict(out, hdr, ctypes.create_string_buffer(dig, 32), want_buf)
        return out.raw, hdr_raw, dig

    def verdict_direct(self, hdr_raw: bytes, dig_raw: bytes, want_cid: str) -> bytes:
        out = ctypes.create_string_buffer(2)
        self._verdict(
            out,
            ctypes.create_string_buffer(hdr_raw, 24),
            ctypes.create_string_buffer(dig_raw, 32),
            ctypes.create_string_buffer(want_cid.encode('ascii'), 52),
        )
        return out.raw


def _patch(data: bytes, off: int, repl: bytes) -> bytes:
    buf = bytearray(data)
    buf[off:off + len(repl)] = repl
    return bytes(buf)


def _find_sec(elf_bytes: bytes, want_name: str):
    e_shoff = struct.unpack_from('<Q', elf_bytes, 40)[0]
    e_shnum, e_shstr = struct.unpack_from('<HH', elf_bytes, 60)
    shstr_off, shstr_sz = struct.unpack_from('<QQ', elf_bytes, e_shoff + 64 * e_shstr + 24)
    shstr = elf_bytes[shstr_off:shstr_off + shstr_sz]
    for i in range(e_shnum):
        h = e_shoff + 64 * i
        nm_off = struct.unpack_from('<I', elf_bytes, h)[0]
        end = shstr.index(0, nm_off)
        nm = shstr[nm_off:end].decode('ascii', errors='replace')
        if nm == want_name:
            return i, h, nm_off, shstr_off
    raise ValueError(f'section {want_name} not found')


def _find_sec_by_type(elf_bytes: bytes, want_ty: int):
    e_shoff = struct.unpack_from('<Q', elf_bytes, 40)[0]
    e_shnum = struct.unpack_from('<H', elf_bytes, 60)[0]
    for i in range(e_shnum):
        h = e_shoff + 64 * i
        ty = struct.unpack_from('<I', elf_bytes, h + 4)[0]
        if ty == want_ty:
            return i, h
    raise ValueError(f'section type {want_ty} not found')


def _replace_sec_name(elf_bytes: bytes, old_name: str, new_name: bytes) -> bytes:
    _, h, _, shstr_off = _find_sec(elf_bytes, old_name)
    e_shoff = struct.unpack_from('<Q', elf_bytes, 40)[0]
    e_shstr = struct.unpack_from('<H', elf_bytes, 62)[0]
    st_h = e_shoff + 64 * e_shstr
    st_off, st_sz = struct.unpack_from('<QQ', elf_bytes, st_h + 24)
    # Append new NUL-terminated section name to end of file, relocate .shstrtab there
    old_tab = elf_bytes[st_off:st_off + st_sz]
    new_off_in_tab = len(old_tab)
    new_tab = old_tab + new_name + b'\x00'
    new_tab_file_off = len(elf_bytes)
    buf = bytearray(elf_bytes + new_tab)
    struct.pack_into('<Q', buf, st_h + 24, new_tab_file_off)
    struct.pack_into('<Q', buf, st_h + 32, len(new_tab))
    struct.pack_into('<I', buf, h, new_off_in_tab)
    return bytes(buf)


def build_adversarial_controls(base_elf: bytes, base_cid: str):
    """Construct 38 ELF64/BLAKE3/CID mutations that MUST all be refused (`b'0\\n'`)."""
    e_shoff = struct.unpack_from('<Q', base_elf, 40)[0]
    e_shnum, e_shstr = struct.unpack_from('<HH', base_elf, 60)
    _, h_text, _, _ = _find_sec(base_elf, '.text')
    _, h_ocl, _, _ = _find_sec(base_elf, '.ode.ocl')
    _, h_proof, _, _ = _find_sec(base_elf, '.ode.proof')
    _, h_sym = _find_sec_by_type(base_elf, 2)
    sym_off, sym_sz = struct.unpack_from('<QQ', base_elf, h_sym + 24)
    ocl_off, ocl_sz = struct.unpack_from('<QQ', base_elf, h_ocl + 24)
    # Locate the first global symbol and the first local symbol >= 1
    nsyms = sym_sz // 24
    glob_k = next(k for k in range(1, nsyms) if (base_elf[sym_off + 24 * k + 4] >> 4) == 1)
    loc_k = next(k for k in range(1, nsyms) if (base_elf[sym_off + 24 * k + 4] >> 4) == 0)
    # Locate .rela.text
    _, h_rela, _, _ = _find_sec(base_elf, '.rela.text')
    rela_off = struct.unpack_from('<Q', base_elf, h_rela + 24)[0]

    # Pick a dummy non-special section to rename into hook names (append one extra empty NOBITS section)
    def with_extra_section(sh_type: int, sh_flags: int, name_bytes: bytes) -> bytes:
        old_tbl = base_elf[e_shoff:e_shoff + 64 * e_shnum]
        st_h = e_shoff + 64 * e_shstr
        st_off, st_sz = struct.unpack_from('<QQ', base_elf, st_h + 24)
        old_tab = base_elf[st_off:st_off + st_sz]
        nm_off = len(old_tab)
        new_tab = old_tab + name_bytes + b'\x00'
        new_tab_off = len(base_elf)
        new_tbl_off = new_tab_off + len(new_tab)
        extra_hdr = bytearray(64)
        struct.pack_into('<IIQQQQIIQQ', extra_hdr, 0, nm_off, sh_type, sh_flags, 0, 0, 0, 0, 0, 1, 0)
        new_tbl = bytearray(old_tbl + extra_hdr)
        struct.pack_into('<Q', new_tbl, 64 * e_shstr + 24, new_tab_off)
        struct.pack_into('<Q', new_tbl, 64 * e_shstr + 32, len(new_tab))
        buf = bytearray(base_elf + new_tab + new_tbl)
        struct.pack_into('<Q', buf, 40, new_tbl_off)
        struct.pack_into('<H', buf, 60, e_shnum + 1)
        return bytes(buf)

    wrong_cid = ('a' if base_cid[0] != 'a' else 'b') + base_cid[1:]
    sym_str_idx = struct.unpack_from('<I', base_elf, h_sym + 40)[0]
    sym_str_off = struct.unpack_from('<Q', base_elf, e_shoff + 64 * sym_str_idx + 24)[0]
    glob_nm_off = struct.unpack_from('<I', base_elf, sym_off + 24 * glob_k)[0]

    return [
        ('empty_file', b'', base_cid),
        ('truncated_63b', base_elf[:63], base_cid),
        ('bad_magic', _patch(base_elf, 0, b'\x00'), base_cid),
        ('elf32_class', _patch(base_elf, 4, b'\x01'), base_cid),
        ('big_endian', _patch(base_elf, 5, b'\x02'), base_cid),
        ('bad_ei_version', _patch(base_elf, 6, b'\x02'), base_cid),
        ('et_exec', _patch(base_elf, 16, struct.pack('<H', 2)), base_cid),
        ('et_dyn', _patch(base_elf, 16, struct.pack('<H', 3)), base_cid),
        ('em_riscv', _patch(base_elf, 18, struct.pack('<H', 243)), base_cid),
        ('bad_ehsize', _patch(base_elf, 52, struct.pack('<H', 60)), base_cid),
        ('bad_shentsize', _patch(base_elf, 58, struct.pack('<H', 60)), base_cid),
        ('shnum_1', _patch(base_elf, 60, struct.pack('<H', 1)), base_cid),
        ('shnum_65', _patch(base_elf, 60, struct.pack('<H', 65)), base_cid),
        ('shoff_oob', _patch(base_elf, 40, struct.pack('<Q', len(base_elf))), base_cid),
        ('shstrndx_0', _patch(base_elf, 62, struct.pack('<H', 0)), base_cid),
        ('sec0_nonnull', _patch(base_elf, e_shoff + 4, struct.pack('<I', 1)), base_cid),
        ('shstrtab_not_strtab', _patch(base_elf, e_shoff + 64 * e_shstr + 4, struct.pack('<I', 1)), base_cid),
        ('hook_sht_init_array', with_extra_section(14, 0, b'.x'), base_cid),
        ('hook_sht_fini_array', with_extra_section(15, 0, b'.x'), base_cid),
        ('hook_sht_preinit_array', with_extra_section(16, 0, b'.x'), base_cid),
        ('hook_name_init', with_extra_section(8, 0, b'.init'), base_cid),
        ('hook_name_fini', with_extra_section(8, 0, b'.fini'), base_cid),
        ('hook_name_init_array_dot', with_extra_section(8, 0, b'.init_array.0'), base_cid),
        ('hook_name_fini_array_dot', with_extra_section(8, 0, b'.fini_array.9'), base_cid),
        ('hook_name_ctors', with_extra_section(8, 0, b'.ctors'), base_cid),
        ('extra_exec_section', with_extra_section(8, 6, b'.sneaky'), base_cid),
        ('writable_text', _patch(base_elf, h_text + 8, struct.pack('<Q', 7)), base_cid),
        ('alloc_ode_ocl', _patch(base_elf, h_ocl + 8, struct.pack('<Q', 2)), base_cid),
        ('missing_ode_ocl', _replace_sec_name(base_elf, '.ode.ocl', b'.ode.xxx'), base_cid),
        ('missing_ode_proof', _replace_sec_name(base_elf, '.ode.proof', b'.ode.prxxx'), base_cid),
        ('ocl_over_1mib', _patch(base_elf, h_ocl + 32, struct.pack('<Q', 1048577)), base_cid),
        ('shn_undef_sym', _patch(base_elf, sym_off + 24 * loc_k + 6, struct.pack('<H', 0)), base_cid),
        ('two_global_exports', _patch(base_elf, sym_off + 24 * loc_k + 4, bytes([(1 << 4) | 2])), base_cid),
        ('weak_export', _patch(base_elf, sym_off + 24 * glob_k + 4, bytes([(2 << 4) | 2])), base_cid),
        ('wrong_export_name', _patch(base_elf, sym_str_off + glob_nm_off + 4, b'x' if base_cid[0] != 'x' else b'y'), base_cid),
        ('sht_rel_on_text', _patch(base_elf, h_rela + 4, struct.pack('<I', 9)), base_cid),
        ('bad_rela_type_x86', _patch(base_elf, rela_off + 8, struct.pack('<I', 1)), base_cid),
        ('ocl_body_bitflip', _patch(base_elf, ocl_off, bytes([base_elf[ocl_off] ^ 1])), base_cid),
        ('wrong_want_cid', base_elf, wrong_cid),
    ]


def run_shadow(elf_gate_x86, b32_verdict_x86, b3_stream_x86, real_objects):
    """Run the linked proof-carrying gate on real objects + adversarial controls."""
    with TemporaryDirectory() as tmp:
        gate = NativeGate(elf_gate_x86, b32_verdict_x86, b3_stream_x86, tmp)
        all_objs = list(real_objects) + [
            m for m in gate.stream_members if m not in real_objects
        ]
        # Verify real objects agree 100% with Python ode_audit + ode_canon
        arm_with_rela = None
        for obj_path in all_objs:
            raw = Path(obj_path).read_bytes()
            elf = ode_audit.parse_elf64(raw)
            claim, = elf['by_name']['.ode.ocl']
            py_cid = ode_canon.blake3_b32(claim['body'])
            py_dig = ode_canon.blake3_256(claim['body'])
            verdict, hdr, dig = gate.check(raw, py_cid)
            if hdr[0] != 1:
                raise AssertionError(f'{obj_path}: elf_gate refused valid object')
            ocl_off, ocl_sz = struct.unpack_from('<QQ', hdr, 8)
            if raw[ocl_off:ocl_off + ocl_sz] != claim['body']:
                raise AssertionError(f'{obj_path}: .ode.ocl slice mismatch')
            if dig != py_dig:
                raise AssertionError(f'{obj_path}: streaming BLAKE3-256 mismatch')
            if verdict != b'1\n':
                raise AssertionError(f'{obj_path}: gate_verdict returned {verdict!r}')
            if arm_with_rela is None and struct.unpack_from('<H', raw, 18)[0] == EM_AARCH64 and '.rela.text' in elf['by_name']:
                arm_with_rela = (raw, py_cid)
        # Run 39 ELF/BLAKE3/CID controls against elf_gate_x86.o itself (self-gating!)
        base_raw = Path(elf_gate_x86).read_bytes()
        base_elf = ode_audit.parse_elf64(base_raw)
        base_cid = ode_canon.blake3_b32(base_elf['by_name']['.ode.ocl'][0]['body'])
        controls = build_adversarial_controls(base_raw, base_cid)
        if arm_with_rela is not None:
            arm_raw, arm_cid = arm_with_rela
            _, h_arm_rela, _, _ = _find_sec(arm_raw, '.rela.text')
            arm_rela_off = struct.unpack_from('<Q', arm_raw, h_arm_rela + 24)[0]
            controls.append(('bad_rela_type_arm64', _patch(arm_raw, arm_rela_off + 8, struct.pack('<I', 257)), arm_cid))
        for label, bad_bytes, cid in controls:
            verdict, _, _ = gate.check(bad_bytes, cid)
            if verdict != b'0\n':
                raise AssertionError(f'control {label!r} was NOT refused: got {verdict!r}')
        # Direct 1-bit flip in the 32-byte digest with valid elf_hdr[0] == 1
        ok_verdict, ok_hdr, ok_dig = gate.check(base_raw, base_cid)
        assert ok_verdict == b'1\n'
        flipped_dig = bytes([ok_dig[0] ^ 1]) + ok_dig[1:]
        if gate.verdict_direct(ok_hdr, flipped_dig, base_cid) != b'0\n':
            raise AssertionError('control direct_digest_bitflip was NOT refused')
    return len(all_objs), len(controls) + 1


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('elf_gate_x86')
    p.add_argument('b32_verdict_x86')
    p.add_argument('b3_stream_x86')
    p.add_argument('extra_objects', nargs='*')
    args = p.parse_args()
    objs = [args.elf_gate_x86, args.b32_verdict_x86, *args.extra_objects]
    n_real, n_ctrl = run_shadow(args.elf_gate_x86, args.b32_verdict_x86, args.b3_stream_x86, objs)
    print(f'run: {n_real} real objects accepted, {n_ctrl}/{n_ctrl} adversarial controls refused')


if __name__ == '__main__':
    main()
