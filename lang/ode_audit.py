"""Binary-first auditor (`audit`), hash-bound packager (`pack`), and `.ocl` spec evaluator.

Implements the auditor workflow documented in `docs/ODE-FOR-AUDITORS.md`:
  - Contracts have NO name: their sole identifier is the 52-character lowercase
    RFC 4648 base-32 BLAKE3-256 hash (without padding) of their canonical `.ocl` form (`[a-z2-7]{52}`).
  - Exported FFI linker symbols are bound directly to that hash: `ode_<52-char-b32>`.
  - Canonical `.ocl` bytes are embedded in a non-allocated (`sh_flags = 0`) ELF section
    named `.ode.ocl`. The complete certificate travels with it in `.ode.proof`.
  - `audit_binary` checks 100% executable/symbol coverage, rejects startup hooks and extra
    executable sections, validates .ode.ocl canonicality and the expected contract ID, gives
    the decoded statement and supplied proof to the selected verifiers, and
    reports BOTH 52-character base-32 digests: `BLAKE3(binary)` and `BLAKE3(contract)`.
"""

import hmac
import json
import os
import re
import struct
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "proof-core"), os.path.join(ROOT, "kcheck"),
          os.path.join(ROOT, "arm64"), os.path.join(ROOT, "core"), os.path.join(ROOT, "advice")):
    if d not in sys.path:
        sys.path.insert(0, d)

import ode
import ode_canon
import statement
import kdecode
import obj as arm64_obj

EM_X86_64 = 62
EM_AARCH64 = 183

SHT_PROGBITS = 1
SHT_SYMTAB = 2
SHT_STRTAB = 3
SHT_RELA = 4
SHT_REL = 9
SHT_INIT_ARRAY = 14
SHT_FINI_ARRAY = 15
SHT_PREINIT_ARRAY = 16

SHF_WRITE = 0x1
SHF_ALLOC = 0x2
SHF_EXECINSTR = 0x4
SHF_INFO_LINK = 0x40

STB_LOCAL = 0
STB_GLOBAL = 1
STB_WEAK = 2

STT_OBJECT = 1
STT_FUNC = 2
STT_SECTION = 3

R_X86_64_PC32 = 2
R_X86_64_PLT32 = 4
R_AARCH64_JUMP26 = 282
R_AARCH64_CALL26 = 283

PROOF_SECTION = ".ode.proof"
HELPERS_BEGIN = "=== ode-helpers ==="
PROOF_BEGIN = "=== ode-proof ==="

FORBIDDEN_HOOK_TYPES = frozenset({SHT_INIT_ARRAY, SHT_FINI_ARRAY, SHT_PREINIT_ARRAY})
FORBIDDEN_HOOK_NAMES = frozenset({
    ".init", ".fini", ".init_array", ".fini_array", ".preinit_array", ".ctors", ".dtors",
})
FORBIDDEN_HOOK_PREFIXES = (".init_array.", ".fini_array.", ".preinit_array.", ".ctors.", ".dtors.")

# Standard x86-64 alignment NOP encodings (1..9 bytes) and AArch64 4-byte NOP (`0xd503201f` LE).
_X86_NOPS = (
    b"\x90",
    b"\x66\x90",
    b"\x0f\x1f\x00",
    b"\x0f\x1f\x40\x00",
    b"\x0f\x1f\x44\x00\x00",
    b"\x66\x0f\x1f\x44\x00\x00",
    b"\x0f\x1f\x80\x00\x00\x00\x00",
    b"\x0f\x1f\x84\x00\x00\x00\x00\x00",
    b"\x66\x0f\x1f\x84\x00\x00\x00\x00\x00",
)
_ARM64_NOP = b"\x1f\x20\x03\xd5"


def _up(n, align):
    align = max(align, 1)
    return (n + align - 1) & ~(align - 1)


def _cstr(buf, off):
    if off < 0 or off >= len(buf):
        raise ValueError(f"ELF string offset {off} out of range (len {len(buf)})")
    end = buf.find(b"\x00", off)
    if end < 0:
        raise ValueError(f"unterminated ELF string at offset {off}")
    return buf[off:end].decode("utf-8", errors="replace")


# ---------------------------------------------------------------------------
# ELF64 relocatable parser & surgical builders (x86-64 + AArch64)
# ---------------------------------------------------------------------------

def parse_elf64(data):
    """Parse a little-endian ELF64 relocatable object file."""
    if len(data) < 64 or data[:4] != b"\x7fELF":
        raise ValueError("not an ELF binary (missing 0x7fELF header)")
    if data[4] != 2 or data[5] != 1:
        raise ValueError(f"only little-endian ELF64 is supported (class={data[4]}, data={data[5]})")
    (e_type, e_machine, e_version, _entry, _phoff, e_shoff, _flags, _ehsize,
     _phentsize, _phnum, e_shentsize, e_shnum, e_shstrndx) = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    if e_type != 1:
        raise ValueError(f"expected ELF relocatable object (ET_REL=1), got e_type={e_type}")
    if e_machine == EM_X86_64:
        target = "x86-64"
    elif e_machine == EM_AARCH64:
        target = "arm64"
    else:
        raise ValueError(f"unsupported ELF machine {e_machine} (supported: x86-64=62, arm64=183)")
    if e_shentsize != 64 or e_shnum == 0 or e_shoff + e_shentsize * e_shnum > len(data):
        raise ValueError("malformed ELF section header table")
    if e_shstrndx >= e_shnum:
        raise ValueError("malformed ELF shstrtab index")

    raw_secs = []
    for i in range(e_shnum):
        off = e_shoff + i * 64
        fields = struct.unpack_from("<IIQQQQIIQQ", data, off)
        sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_align, sh_entsize = fields
        body = b"" if sh_type == 8 else data[sh_offset : sh_offset + sh_size]
        if sh_type != 8 and sh_offset + sh_size > len(data):
            raise ValueError(f"ELF section {i} extends past end of file")
        raw_secs.append({
            "idx": i,
            "sh_name": sh_name,
            "type": sh_type,
            "flags": sh_flags,
            "addr": sh_addr,
            "offset": sh_offset,
            "size": sh_size,
            "link": sh_link,
            "info": sh_info,
            "align": sh_align,
            "entsize": sh_entsize,
            "body": body,
        })

    shstr_body = raw_secs[e_shstrndx]["body"]
    by_name = {}
    for s in raw_secs:
        s["name"] = _cstr(shstr_body, s["sh_name"]) if s["idx"] != 0 else ""
        if s["name"]:
            by_name.setdefault(s["name"], []).append(s)

    symbols = []
    symtabs = [s for s in raw_secs if s["type"] == SHT_SYMTAB]
    if len(symtabs) > 1:
        raise ValueError(f"multiple ELF SHT_SYMTAB sections ({len(symtabs)}) are forbidden")
    symtab_idx = symtabs[0]["idx"] if symtabs else -1
    for st in symtabs:
        if st["link"] >= len(raw_secs):
            raise ValueError("ELF symtab sh_link out of range")
        strtab = raw_secs[st["link"]]["body"]
        if st["size"] % 24 != 0:
            raise ValueError("ELF symtab size is not a multiple of 24")
        for pos in range(0, st["size"], 24):
            st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from("<IBBHQQ", st["body"], pos)
            symbols.append({
                "index": pos // 24,
                "name": _cstr(strtab, st_name) if st_name else "",
                "bind": st_info >> 4,
                "type": st_info & 0xF,
                "other": st_other,
                "shndx": st_shndx,
                "value": st_value,
                "size": st_size,
            })

    return {
        "machine": e_machine,
        "target": target,
        "shstrndx": e_shstrndx,
        "symtab_idx": symtab_idx,
        "sections": raw_secs,
        "by_name": by_name,
        "symbols": symbols,
    }


def _rebuild_elf64(machine, shstrndx, sections):
    """Serialize a parsed ELF64 relocatable section list back to valid ELF64 bytes."""
    blob = bytearray(64)
    headers = [bytes(64)]
    for s in sections[1:]:
        align = max(int(s["align"]), 1)
        blob += bytes(_up(len(blob), align) - len(blob))
        soff = len(blob)
        if s["type"] != 8:
            blob += s["body"]
        headers.append(struct.pack(
            "<IIQQQQIIQQ",
            s["sh_name"], s["type"], s["flags"], s["addr"],
            soff, len(s["body"]) if s["type"] != 8 else s["size"],
            s["link"], s["info"], s["align"], s["entsize"],
        ))
    blob += bytes(_up(len(blob), 8) - len(blob))
    shoff = len(blob)
    for h in headers:
        blob += h
    blob[:64] = (
        b"\x7fELF\x02\x01\x01"
        + bytes(9)
        + struct.pack("<HHIQQQIHHHHHH", 1, machine, 1, 0, 0, shoff, 0, 64, 0, 0, 64, len(headers), shstrndx)
    )
    return bytes(blob)


def append_elf_section(elf_bytes, sec_name, sec_bytes, sh_type=SHT_PROGBITS, sh_flags=0, sh_align=1):
    """Append a new section to an ELF64 relocatable `.o` without disturbing any existing section index."""
    parsed = parse_elf64(elf_bytes)
    if sec_name in parsed["by_name"]:
        raise ValueError(f"ELF object already contains section `{sec_name}`")
    secs = [dict(s) for s in parsed["sections"]]
    shstr = secs[parsed["shstrndx"]]
    shstr_body = bytearray(shstr["body"])
    if not shstr_body.endswith(b"\x00"):
        shstr_body.append(0)
    name_off = len(shstr_body)
    shstr_body.extend(sec_name.encode("utf-8") + b"\x00")
    shstr["body"] = bytes(shstr_body)
    shstr["size"] = len(shstr_body)
    secs.append({
        "idx": len(secs),
        "name": sec_name,
        "sh_name": name_off,
        "type": sh_type,
        "flags": sh_flags,
        "addr": 0,
        "offset": 0,
        "size": len(sec_bytes),
        "link": 0,
        "info": 0,
        "align": sh_align,
        "entsize": 0,
        "body": bytes(sec_bytes),
    })
    return _rebuild_elf64(parsed["machine"], parsed["shstrndx"], secs)


def rename_elf_symbol(elf_bytes, old_name, new_name):
    """Rename an exact symbol in an ELF64 relocatable `.o` while leaving `.text` byte-identical."""
    parsed = parse_elf64(elf_bytes)
    secs = [dict(s) for s in parsed["sections"]]
    symtabs = [s for s in secs if s["type"] == SHT_SYMTAB]
    if len(symtabs) != 1:
        raise ValueError(f"expected 1 .symtab section, found {len(symtabs)}")
    st = symtabs[0]
    strtab_sec = secs[st["link"]]
    strtab = bytearray(strtab_sec["body"])
    sym_buf = bytearray(st["body"])
    renamed = 0
    for pos in range(0, len(sym_buf), 24):
        st_name, st_info, st_other, st_shndx, st_value, st_size = struct.unpack_from("<IBBHQQ", sym_buf, pos)
        cur = _cstr(strtab, st_name) if st_name else ""
        if cur == old_name:
            if not strtab.endswith(b"\x00"):
                strtab.append(0)
            new_off = len(strtab)
            strtab.extend(new_name.encode("utf-8") + b"\x00")
            struct.pack_into("<IBBHQQ", sym_buf, pos, new_off, st_info, st_other, st_shndx, st_value, st_size)
            renamed += 1
    if renamed == 0:
        raise ValueError(f"symbol `{old_name}` not found in ELF .symtab")
    st["body"] = bytes(sym_buf)
    st["size"] = len(sym_buf)
    strtab_sec["body"] = bytes(strtab)
    strtab_sec["size"] = len(strtab)
    return _rebuild_elf64(parsed["machine"], parsed["shstrndx"], secs)


def _is_pure_nop_pad(pad, target):
    """Return True iff `pad` is pure alignment NOP padding (and shorter than 16 bytes)."""
    if not pad:
        return True
    if len(pad) >= 16:
        return False
    if target == "arm64":
        return len(pad) % 4 == 0 and pad == _ARM64_NOP * (len(pad) // 4)
    # Greedy match standard Intel/AMD alignment NOPs (1..9 B).
    pos = 0
    while pos < len(pad):
        matched = False
        for nop in sorted(_X86_NOPS, key=len, reverse=True):
            if pad.startswith(nop, pos):
                pos += len(nop)
                matched = True
                break
        if not matched:
            return False
    return True


VALID_VERIFIERS = ("odeverify", "verify2", "both")


def _find_odeverify(verify_bin=None):
    cand = verify_bin or os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "odeverify")
    if os.path.isfile(cand) and os.access(cand, os.X_OK):
        return cand
    raise FileNotFoundError(
        f"Lean verifier binary not found at `{cand}`; build it with `cd proof-core && lake build odeverify`"
    )


def _find_verify2(verify2_script=None):
    cand = verify2_script or os.path.join(
        ROOT, "proof-core", "verify2-rs", "target", "release", "ode-verify2"
    )
    if os.path.isfile(cand):
        if cand.endswith(".py"):
            return [sys.executable, cand]
        if os.access(cand, os.X_OK):
            return [cand]
    raise FileNotFoundError(
        f"independent Rust verifier binary not found at `{cand}`; "
        f"build it with `cd proof-core/verify2-rs && cargo build --release`"
    )


def embedded_proof(elf):
    """The one certificate in the same snapshot as the code and contract."""
    sections = elf["by_name"].get(PROOF_SECTION, [])
    if len(sections) != 1:
        raise ValueError(f"expected exactly one embedded `{PROOF_SECTION}` section, found {len(sections)}")
    proof = sections[0]
    if proof["type"] != SHT_PROGBITS or proof["flags"] != 0:
        raise ValueError(f"`{PROOF_SECTION}` must be SHT_PROGBITS with sh_flags=0")
    for s in elf["sections"][1:]:
        if s["type"] in (SHT_REL, SHT_RELA) and s["info"] == proof["idx"]:
            raise ValueError(f"relocations targeting `{PROOF_SECTION}` are forbidden")
    return proof["body"]


def read_proof(binary):
    """Read a library's complete certificate, including any helper block."""
    with open(binary, "rb") as f:
        return embedded_proof(parse_elf64(f.read()))


def format_proof_bundle(order, helper_spec_text, raw_proof_text):
    """Wrap helper contracts and the verifier records for the .ode.proof section."""
    if len(order) <= 1 and not helper_spec_text.strip():
        return raw_proof_text
    lines = [HELPERS_BEGIN, "order: " + " ".join(order)]
    if helper_spec_text.strip():
        lines.append(helper_spec_text.rstrip("\n"))
    lines.append(PROOF_BEGIN)
    return "\n".join(lines) + "\n" + raw_proof_text


def split_proof_bundle(proof):
    """Read the helper source only. Return the raw suffix as supplied (bytes or text)."""
    data = proof.encode('utf-8') if isinstance(proof, str) else proof
    begin = HELPERS_BEGIN.encode()
    if not data.startswith((begin + b'\n', begin + b'\r\n')):
        return None, "", proof
    marker = re.search(rb'(?<=[\r\n])' + re.escape(PROOF_BEGIN.encode()) + rb'\r?\n', data)
    if not marker:
        raise ValueError(f"{PROOF_SECTION} begins with `{HELPERS_BEGIN}` but lacks `{PROOF_BEGIN}`")
    hlines = data[:marker.start()].decode('utf-8').splitlines()[1:]
    raw_proof = data[marker.end():]
    if isinstance(proof, str):
        raw_proof = raw_proof.decode('utf-8')
    if not hlines or not hlines[0].startswith("order:"):
        raise ValueError(f"`{HELPERS_BEGIN}` block must start with `order: sym1 sym2 ...`")
    order = hlines[0][len("order:"):].split()
    if not order:
        raise ValueError(f"`order:` line in {PROOF_SECTION} is empty")
    helper_spec = "\n".join(hlines[1:]).strip()
    return order, (helper_spec + "\n" if helper_spec else ""), raw_proof


def _called_symbols(elf_bytes):
    """Return ordered list of called function symbol names referenced by `.rela.text`."""
    elf = parse_elf64(elf_bytes)
    text_secs = elf["by_name"].get(".text", [])
    if not text_secs:
        return []
    text_idx = text_secs[0]["idx"]
    ro_secs = elf["by_name"].get(".rodata", [])
    ro_idx = ro_secs[0]["idx"] if ro_secs else -1
    syms = elf["symbols"]
    called = []
    seen = set()
    for s in elf["sections"]:
        if s["type"] == SHT_RELA and s["info"] == text_idx:
            for pos in range(0, len(s["body"]), 24):
                _off, r_info, _add = struct.unpack_from("<QQq", s["body"], pos)
                r_type = r_info & 0xFFFFFFFF
                rsym = syms[r_info >> 32]
                is_call = (
                    r_type in (R_X86_64_PLT32, R_AARCH64_CALL26, R_AARCH64_JUMP26)
                    or (r_type == R_X86_64_PC32 and rsym["shndx"] != ro_idx)
                )
                if is_call and rsym["name"] and rsym["name"] not in seen:
                    seen.add(rsym["name"])
                    called.append(rsym["name"])
    return called


def merge_elf_objects(units, target, rename_map, export_sym, embedded_ocl_bytes=None):
    """Merge relocatable ELF64 `.o` byte blobs into one clean relocatable ELF64 `.o` (pure Python).

    - `.text` packs all units with 16-byte pure-NOP alignment (pad strictly < 16 bytes).
    - `.rodata` (if any) is kept strictly non-executable (`SHF_ALLOC`, 64-byte aligned).
    - `.symtab` places all `STB_LOCAL` symbols first (section symbol + local `STT_FUNC` helpers),
      followed by the single `STB_GLOBAL` `STT_FUNC` exported symbol `export_sym`.
    - Zero `SHN_UNDEF` symbols remain; any call targeting a symbol outside `rename_map` is refused.
    - If `embedded_ocl_bytes` is provided, appends non-allocated `.ode.ocl` (`sh_flags = 0`).
    """
    if target == "x86-64":
        machine = EM_X86_64
        nop_unit = b"\x90"
    elif target == "arm64":
        machine = EM_AARCH64
        nop_unit = _ARM64_NOP
    else:
        raise ValueError(f"unsupported target `{target}` for ELF merge")

    merged_text = bytearray()
    merged_rodata = bytearray()
    defined_funcs = {}  # new_name -> (text_off, st_size, is_global)
    local_order = []
    reloc_recs = []     # ("rodata", off, rtype, addend) | ("call", off, rtype, new_tgt, addend)

    for u_bytes in units:
        elf = parse_elf64(u_bytes)
        if elf["target"] != target:
            raise ValueError(f"ELF target mismatch during merge: expected {target}, got {elf['target']}")
        text_secs = elf["by_name"].get(".text", [])
        if len(text_secs) != 1 or text_secs[0]["size"] == 0:
            raise ValueError("input ELF unit lacks a single non-empty `.text` section")
        tsec = text_secs[0]
        t_idx = tsec["idx"]

        # Align `.text` to 16 bytes with pure NOPs (pad is always 0..15 bytes).
        pad_len = (-len(merged_text)) % 16
        if pad_len:
            if pad_len % len(nop_unit) != 0:
                raise ValueError(f"alignment pad {pad_len} is not a multiple of instruction width")
            merged_text += nop_unit * (pad_len // len(nop_unit))
        text_base = len(merged_text)
        merged_text += tsec["body"]

        ro_secs = elf["by_name"].get(".rodata", [])
        ro_idx = -1
        ro_base = 0
        if ro_secs:
            if len(ro_secs) != 1:
                raise ValueError("input ELF unit has multiple `.rodata` sections")
            rsec = ro_secs[0]
            ro_idx = rsec["idx"]
            ro_pad = (-len(merged_rodata)) % 64
            if ro_pad:
                merged_rodata += bytes(ro_pad)
            ro_base = len(merged_rodata)
            merged_rodata += rsec["body"]

        syms = elf["symbols"]
        for sym in syms:
            if sym["shndx"] == t_idx and sym["name"] and sym["type"] in (0, STT_FUNC):
                orig = sym["name"]
                if orig not in rename_map:
                    raise ValueError(f"input ELF defines symbol `{orig}` absent from rename_map")
                new_nm = rename_map[orig]
                if new_nm in defined_funcs:
                    raise ValueError(f"duplicate merged function symbol `{new_nm}`")
                is_glob = (new_nm == export_sym)
                defined_funcs[new_nm] = (text_base + sym["value"], sym["size"], is_glob)
                if not is_glob:
                    local_order.append(new_nm)

        for s in elf["sections"]:
            if s["type"] == SHT_RELA and s["info"] == t_idx:
                for pos in range(0, len(s["body"]), 24):
                    r_off, r_info, r_addend = struct.unpack_from("<QQq", s["body"], pos)
                    r_type = r_info & 0xFFFFFFFF
                    rsym = syms[r_info >> 32]
                    if r_type == R_X86_64_PC32 and ro_idx >= 0 and rsym["shndx"] == ro_idx:
                        reloc_recs.append(("rodata", text_base + r_off, R_X86_64_PC32, ro_base + rsym["value"] + r_addend))
                    elif (
                        r_type in (R_X86_64_PLT32, R_AARCH64_CALL26, R_AARCH64_JUMP26)
                        or (r_type == R_X86_64_PC32 and rsym["shndx"] == 0)
                    ):
                        orig_tgt = rsym["name"]
                        if orig_tgt not in rename_map:
                            raise ValueError(
                                f"call to external symbol `{orig_tgt}` is missing from this bundle"
                            )
                        reloc_recs.append(("call", text_base + r_off, r_type, rename_map[orig_tgt], r_addend))
                    else:
                        raise ValueError(f"unsupported relocation type {r_type} to `{rsym['name']}`")

    if export_sym not in defined_funcs:
        raise ValueError(f"exported symbol `{export_sym}` was not defined by any input ELF unit")

    # Assemble clean sections: .text, [.rodata], .note.GNU-stack, [.rela.text], .symtab, .strtab, .shstrtab, [.ode.ocl]
    sec_list = [(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 16, 0, bytes(merged_text))]
    rodata_sec_idx = None
    if merged_rodata:
        rodata_sec_idx = len(sec_list) + 1
        sec_list.append((".rodata", SHT_PROGBITS, SHF_ALLOC, 64, 0, bytes(merged_rodata)))
    sec_list.append((".note.GNU-stack", SHT_PROGBITS, 0, 1, 0, b""))

    strtab = bytearray(b"\x00")
    syms_buf = bytearray(24)  # index 0: STN_UNDEF
    def add_str(nm):
        if not nm:
            return 0
        off = len(strtab)
        strtab.extend(nm.encode("utf-8") + b"\x00")
        return off

    rodata_sym_idx = None
    if rodata_sec_idx is not None:
        rodata_sym_idx = len(syms_buf) // 24
        syms_buf += struct.pack("<IBBHQQ", 0, (STB_LOCAL << 4) | STT_SECTION, 0, rodata_sec_idx, 0, 0)

    sym_idx = {}
    for nm in local_order:
        val, sz, _ = defined_funcs[nm]
        sym_idx[nm] = len(syms_buf) // 24
        syms_buf += struct.pack("<IBBHQQ", add_str(nm), (STB_LOCAL << 4) | STT_FUNC, 0, 1, val, sz)

    first_global = len(syms_buf) // 24
    exp_val, exp_sz, _ = defined_funcs[export_sym]
    sym_idx[export_sym] = first_global
    syms_buf += struct.pack("<IBBHQQ", add_str(export_sym), (STB_GLOBAL << 4) | STT_FUNC, 0, 1, exp_val, exp_sz)

    rela_buf = bytearray()
    for rec in reloc_recs:
        if rec[0] == "rodata":
            _, r_off, r_type, r_add = rec
            rela_buf += struct.pack("<QQq", r_off, (rodata_sym_idx << 32) | r_type, r_add)
        else:
            _, r_off, r_type, tgt_nm, r_add = rec
            if tgt_nm not in sym_idx:
                raise ValueError(f"call target `{tgt_nm}` not defined in merged ELF")
            rela_buf += struct.pack("<QQq", r_off, (sym_idx[tgt_nm] << 32) | r_type, r_add)

    rela_sec_idx = None
    if rela_buf:
        rela_sec_idx = len(sec_list) + 1
        sec_list.append((".rela.text", SHT_RELA, SHF_INFO_LINK, 8, 24, bytes(rela_buf)))

    symtab_sec_idx = len(sec_list) + 1
    strtab_sec_idx = symtab_sec_idx + 1
    shstrtab_sec_idx = strtab_sec_idx + 1
    sec_list.append((".symtab", SHT_SYMTAB, 0, 8, 24, bytes(syms_buf)))
    sec_list.append((".strtab", SHT_STRTAB, 0, 1, 0, bytes(strtab)))

    extra_names = [".shstrtab"]
    if embedded_ocl_bytes is not None:
        extra_names.append(".ode.ocl")
    shstr = bytearray(b"\x00")
    sh_names = {}
    for sname in [x[0] for x in sec_list] + extra_names:
        sh_names[sname] = len(shstr)
        shstr.extend(sname.encode("utf-8") + b"\x00")
    sec_list.append((".shstrtab", SHT_STRTAB, 0, 1, 0, bytes(shstr)))
    if embedded_ocl_bytes is not None:
        sec_list.append((".ode.ocl", SHT_PROGBITS, 0, 1, 0, bytes(embedded_ocl_bytes)))

    rebuilt = [None]
    for idx, (sname, stype, sflags, salign, sentsize, sbytes) in enumerate(sec_list, 1):
        rebuilt.append({
            "sh_name": sh_names[sname],
            "type": stype,
            "flags": sflags,
            "addr": 0,
            "body": sbytes,
            "size": len(sbytes),
            "link": symtab_sec_idx if idx == rela_sec_idx else (strtab_sec_idx if idx == symtab_sec_idx else 0),
            "info": 1 if idx == rela_sec_idx else (first_global if idx == symtab_sec_idx else 0),
            "align": salign,
            "entsize": sentsize,
        })
    return _rebuild_elf64(machine, shstrtab_sec_idx, rebuilt)


# ---------------------------------------------------------------------------
# Binary-first auditor (`ode_tool.py audit`)
# ---------------------------------------------------------------------------

def _extract_ocl_obligations(canonical_ocl):
    """Extract caller obligations (`requires`, `needs`, `stack`) and callee `trace` policy from canonical Ode 2.0 `.ocl`."""
    import ode2_parse as o2p
    import ode2_ocl as o2o
    from ode2_type import _is_trace_type

    reqs = []
    needs = []
    stack = None
    trace_items = []
    try:
        ast = o2p.parse_ode2(canonical_ocl or "", src="<ocl>")
    except Exception as exc:
        raise ValueError(f"cannot extract obligations from malformed canonical `.ocl`: {exc}") from exc
    cd = next((it for it in ast.items if isinstance(it, o2p.ContractDecl)), None)
    if cd is None:
        raise ValueError("cannot extract obligations: canonical `.ocl` contains no `contract` block")
    for p in cd.params:
        b = p.ty.base
        if isinstance(b, o2p.PredType):
            reqs.append(o2o.format_expr(b.pred))
            b = b.base
        if isinstance(b, o2p.IntType):
            if b.lo is not None and not (isinstance(b.lo, o2p.IntLit) and b.lo.value == 0):
                reqs.append(f"{p.name} >= {o2o.format_expr(b.lo)}")
            if b.hi is not None:
                op = "<=" if b.inclusive else "<"
                reqs.append(f"{p.name} {op} {o2o.format_expr(b.hi)}")
            if _is_trace_type(p.ty):
                trace_items.append(p.name)
        elif isinstance(b, o2p.PrimType) and b.name == "bool":
            if _is_trace_type(p.ty):
                trace_items.append(p.name)
        elif isinstance(b, o2p.RefType):
            ib = b.inner.base
            al = max(p.ty.align, b.inner.align)
            if al >= 2:
                reqs.append(f"aligned({p.name}, {al})")
            if isinstance(ib, o2p.SliceType):
                if b.mode != "out" and _is_trace_type(p.ty):
                    trace_items.append(p.name)
                trace_items.append(f"{p.name}.len")
            elif b.mode != "out" and _is_trace_type(p.ty):
                trace_items.append(p.name)
    for cl in cd.contracts:
        if cl.kind == "requires":
            for e in cl.items:
                reqs.append(o2o.format_expr(e))
        elif cl.kind == "needs":
            for feat in cl.items:
                if feat not in needs:
                    needs.append(feat)
        elif cl.kind == "stack" and cl.items:
            stack = o2o.format_expr(cl.items[0])
        elif cl.kind == "reveal":
            for e in cl.items:
                trace_items.append(o2o.format_expr(e))
    trace_dedup = list(dict.fromkeys(trace_items))
    return {
        "requires": reqs,
        "requires_count": len(reqs),
        "needs": needs,
        "stack": stack if stack is not None else "0",
        "trace": ", ".join(trace_dedup) if trace_dedup else "nothing",
    }


def audit_binary(
    bin_path,
    *,
    expect_contract=None,
    contract_path=None,
    verify_bin=None,
    verifier="odeverify",
    verify2_script=None,
    review_contract=False,
):
    """Audit a compiled ELF64 binary directly against its canonical contract and embedded proof.

    Supports both single-function `.o` files and multi-function `.o` bundles containing `STB_LOCAL`
    callees whose contracts and custom calling conventions travel inside `.ode.proof`.
    Only a producer may search for a proof.

    `verifier` chooses which proof verifier(s) check the binary:
      - `"odeverify"` (default): Lean 4 verifier (`proof-core/.lake/build/bin/odeverify`).
      - `"verify2"`: standalone Rust second verifier (`proof-core/verify2-rs`, no Lean needed).
      - `"both"`: runs both `odeverify` and `ode-verify2` on the exact same statement and proof,
        returning `"shown"` only if both verifiers independently agree on `"shown"`.
    """
    errors = []
    if verifier not in VALID_VERIFIERS:
        return {
            "verdict": "refused",
            "errors": [f"unknown verifier {verifier!r}; expected one of {', '.join(VALID_VERIFIERS)}"],
        }
    if not os.path.isfile(bin_path):
        return {"verdict": "refused", "errors": [f"binary not found: {bin_path}"]}
    with open(bin_path, "rb") as f:
        bin_bytes = f.read()
    binary_b32 = ode_canon.blake3_b32(bin_bytes)

    if expect_contract is not None or contract_path is not None:
        audit_mode = "match_expected"
    elif review_contract:
        audit_mode = "review_embedded"
    else:
        audit_mode = "validate_embedded"

    res = {
        "binary": bin_path,
        "binary_b32": binary_b32,
        "audit_mode": audit_mode,
        "expect_contract": expect_contract,
        "contract_b32": None,
        "symbol": None,
        "target": None,
        "abi": None,
        "contract_source": None,
        "canonical_ocl": None,
        "obligations": None,
        "front_end": "ELF64 + decoder (Python)",
        "coverage": {},
        "verdict": "refused",
        "errors": errors,
    }

    # 1. Validate --expect-contract format upfront (refuse truncated prefixes loudly!).
    if expect_contract is not None:
        if not ode_canon.B32_RE.fullmatch(expect_contract):
            errors.append(
                f"--expect-contract must be a full 52-character lowercase base-32 BLAKE3 digest "
                f"([a-z2-7]{{52}}), got {expect_contract!r} (len {len(expect_contract)})"
            )
            return res

    # 2. Parse ELF64 structure.
    try:
        elf = parse_elf64(bin_bytes)
    except ValueError as exc:
        errors.append(f"ELF parse error: {exc}")
        return res
    target = elf["target"]
    res["target"] = target
    res["abi"] = "AAPCS64 (arm64 C ABI)" if target == "arm64" else "SysV AMD64 (x86-64 C ABI)"

    # 3. Reject startup/teardown hooks and extra executable sections.
    for s in elf["sections"][1:]:
        nm = s["name"]
        if (
            s["type"] in FORBIDDEN_HOOK_TYPES
            or nm in FORBIDDEN_HOOK_NAMES
            or any(nm.startswith(pfx) for pfx in FORBIDDEN_HOOK_PREFIXES)
        ):
            errors.append(f"forbidden startup/teardown hook section `{nm}` (type={s['type']}, size={s['size']})")
        if (s["flags"] & SHF_EXECINSTR) and nm != ".text":
            errors.append(f"unexpected executable section `{nm}` outside `.text` (size={s['size']})")

    text_secs = elf["by_name"].get(".text", [])
    if len(text_secs) != 1 or text_secs[0]["size"] == 0:
        errors.append(f"expected exactly 1 non-empty `.text` section, found {len(text_secs)}")
        return res
    text_sec = text_secs[0]
    if text_sec["flags"] & SHF_WRITE:
        errors.append(f"`.text` section must not be writable (SHF_WRITE set, sh_flags=0x{text_sec['flags']:x})")
        return res
    text_idx = text_sec["idx"]
    text_bytes = text_sec["body"]
    ro_idxs = {s["idx"] for s in elf["by_name"].get(".rodata", [])}
    symtab_idx = elf["symtab_idx"]
    nsyms = len(elf["symbols"])
    for s in elf["sections"][1:]:
        if s["type"] == SHT_REL and (s["info"] == text_idx or s["info"] in ro_idxs):
            errors.append(
                f"unsupported SHT_REL relocation section `{s['name']}` targeting section {s['info']}"
            )
            return res
        if s["type"] == SHT_RELA and s["info"] in ro_idxs:
            errors.append(
                f"relocation section `{s['name']}` targeting verified `.rodata` is forbidden"
            )
            return res
        if s["type"] == SHT_RELA and s["info"] == text_idx:
            if s["link"] != symtab_idx:
                errors.append(
                    f"relocation section `{s['name']}` links symtab {s['link']} != audited `.symtab` ({symtab_idx})"
                )
                return res
            if s["size"] % 24 != 0:
                errors.append(f"relocation section `{s['name']}` size {s['size']} is not a multiple of 24")
                return res
            for pos in range(0, s["size"], 24):
                _roff, r_info, _radd = struct.unpack_from("<QQq", s["body"], pos)
                r_sym = r_info >> 32
                if r_sym >= nsyms:
                    errors.append(f"relocation in `{s['name']}` references out-of-range symbol index {r_sym}")
                    return res

    # 4. Extract & validate `.ode.ocl` (and/or `--contract`).
    ocl_secs = elf["by_name"].get(".ode.ocl", [])
    if len(ocl_secs) > 1:
        errors.append(f"multiple `.ode.ocl` sections ({len(ocl_secs)}) are forbidden")
        return res
    embedded_ocl = None
    embedded_b32 = None
    if ocl_secs:
        os_sec = ocl_secs[0]
        if os_sec["flags"] != 0:
            errors.append(f"`.ode.ocl` section must be non-allocated/non-executable (sh_flags=0), got 0x{os_sec['flags']:x}")
        try:
            embedded_ocl = os_sec["body"].decode("utf-8")
        except UnicodeDecodeError as exc:
            errors.append(f"`.ode.ocl` is not valid UTF-8: {exc}")
            return res
        if not ode_canon.is_canonical(embedded_ocl):
            errors.append("`.ode.ocl` is not in canonical form (contains comments, author names, unused defs, or non-canonical formatting)")
            return res
        embedded_b32 = ode_canon.blake3_b32(embedded_ocl.encode("utf-8"))

    ext_ocl = None
    ext_b32 = None
    if contract_path is not None:
        if not os.path.isfile(contract_path):
            errors.append(f"contract file not found: {contract_path}")
            return res
        with open(contract_path, "r", encoding="utf-8") as f:
            raw_ext = f.read()
        try:
            ext_info = ode_canon.canonicalize(raw_ext)
            ode_canon.check_ocl_filename(contract_path, ext_info["contract_id"])
        except Exception as exc:
            errors.append(f"failed to canonicalize `--contract {contract_path}`: {exc}")
            return res
        ext_ocl = ext_info["canonical"]
        ext_b32 = ext_info["contract_id"]

    if embedded_ocl is not None and ext_ocl is not None:
        if not hmac.compare_digest(embedded_b32, ext_b32):
            errors.append(
                f"contract mismatch: embedded `.ode.ocl` is {embedded_b32} but `--contract` is {ext_b32}"
            )
            return res
        canonical_ocl = embedded_ocl
        contract_b32 = embedded_b32
        res["contract_source"] = "embedded .ode.ocl (matched --contract)"
    elif embedded_ocl is not None:
        canonical_ocl = embedded_ocl
        contract_b32 = embedded_b32
        res["contract_source"] = "embedded .ode.ocl"
    elif ext_ocl is not None:
        canonical_ocl = ext_ocl
        contract_b32 = ext_b32
        res["contract_source"] = f"external {contract_path}"
    else:
        errors.append("binary has no embedded `.ode.ocl` section and no `--contract` file was provided")
        return res

    res["contract_b32"] = contract_b32
    res["canonical_ocl"] = canonical_ocl
    res["obligations"] = _extract_ocl_obligations(canonical_ocl)

    # 5. Compare against --expect-contract if supplied.
    if expect_contract is not None and not hmac.compare_digest(expect_contract, contract_b32):
        errors.append(
            f"contract hash mismatch: expected {expect_contract}, binary carries {contract_b32}"
        )
        return res

    # 6. Check exported, local, and undefined symbols (100% symbol coverage + hash-bound symbol rule).
    exotic_binds = [
        (sym["name"], sym["bind"]) for sym in elf["symbols"]
        if sym["index"] != 0 and sym["bind"] not in (STB_LOCAL, STB_GLOBAL, STB_WEAK)
    ]
    if exotic_binds:
        errors.append(f"unsupported ELF symbol binding(s) outside LOCAL/GLOBAL/WEAK: {exotic_binds}")
        return res
    defined_exports = [
        sym for sym in elf["symbols"]
        if sym["bind"] in (STB_GLOBAL, STB_WEAK) and sym["shndx"] != 0
    ]
    if len(defined_exports) != 1:
        names = [s["name"] for s in defined_exports]
        errors.append(f"expected exactly 1 exported symbol, found {len(defined_exports)}: {names}")
        return res
    exp = defined_exports[0]
    exp_sym = exp["name"]
    res["symbol"] = exp_sym
    if exp["shndx"] != text_idx or exp["type"] != STT_FUNC:
        errors.append(f"exported symbol `{exp_sym}` is not a `.text` function (shndx={exp['shndx']}, type={exp['type']})")
    expected_hash_sym = ode_canon.ode_symbol(contract_b32)
    if embedded_ocl is not None and exp_sym != expected_hash_sym:
        errors.append(
            f"exported symbol `{exp_sym}` does not match canonical contract hash symbol `{expected_hash_sym}`"
        )

    undef_syms = [
        sym["name"] for sym in elf["symbols"]
        if sym["index"] != 0 and sym["shndx"] == 0
    ]
    if undef_syms:
        errors.append(f"binary has external undefined symbol(s) outside verified `.text`: {undef_syms}")

    local_funcs = {}
    for sym in elf["symbols"]:
        if sym["bind"] == STB_LOCAL and sym["shndx"] == text_idx:
            if sym["type"] == STT_SECTION:
                continue
            if sym["type"] != STT_FUNC or not sym["name"]:
                errors.append(f"non-function local symbol `{sym['name']}` in `.text` (type={sym['type']})")
                continue
            if sym["name"] == exp_sym or sym["name"] in local_funcs:
                errors.append(f"duplicate local function symbol `{sym['name']}` in `.text`")
                continue
            local_funcs[sym["name"]] = sym

    if errors:
        return res

    # 7. Read the supplied proof and match its functions to the object.
    bound_spec = ode_canon.bind_symbol(canonical_ocl, exp_sym)
    try:
        evidence = embedded_proof(elf)
        res["proof_bytes"] = len(evidence)
        p_order, helper_spec, raw_proof = split_proof_bundle(evidence)
    except ValueError as exc:
        errors.append(f"malformed embedded proof: {exc}")
        return res
    if local_funcs:
        if p_order is None:
            errors.append(
                f"extra local function symbol(s) in `.text` with no helper proof block: {sorted(local_funcs)}"
            )
            return res
        if len(p_order) != len(set(p_order)):
            errors.append(f"duplicate symbol in proof `order:` line: {p_order}")
            return res
        if p_order[-1] != exp_sym:
            errors.append(
                f"proof `order:` must end with exported symbol `{exp_sym}`, got `{p_order[-1]}`"
            )
            return res
        if set(p_order[:-1]) != set(local_funcs.keys()):
            missing = sorted(set(local_funcs.keys()) - set(p_order[:-1]))
            extra = sorted(set(p_order[:-1]) - set(local_funcs.keys()))
            errors.append(
                f"local function set mismatch between `.text` and `.ode.proof` "
                f"(missing from proof={missing}, absent from `.text`={extra})"
            )
            return res
        try:
            checked_sp = ode.with_proof(bound_spec, helper_spec)
        except BaseException as exc:
            errors.append(f"helper specification in `.ode.proof` refused: {exc}")
            return res
        for hsym in p_order[:-1]:
            if hsym not in checked_sp.contracts:
                errors.append(f"helper specification in `.ode.proof` lacks a contract for `{hsym}`")
                return res
        order = p_order
        combined_spec = bound_spec + "\n" + helper_spec
    else:
        if p_order is not None:
            if p_order != [exp_sym]:
                errors.append(f"single-function binary cannot carry extra helper proof entries: {p_order}")
                return res
        order = [exp_sym]
        if helper_spec.strip():
            try:
                checked_sp = ode.with_proof(bound_spec, helper_spec)
            except BaseException as exc:
                errors.append(f"helper specification in `.ode.proof` refused: {exc}")
                return res
            extra_contracts = set(checked_sp.contracts.keys()) - {exp_sym}
            if extra_contracts:
                errors.append(f"single-function binary cannot carry helper contracts: {sorted(extra_contracts)}")
                return res
            combined_spec = bound_spec + "\n" + helper_spec
        else:
            combined_spec = bound_spec

    with tempfile.TemporaryDirectory(prefix="ode_audit_") as tmp:
        # All decoders take paths. Give them the same bytes that supplied
        # the digest, section table, symbols and embedded contract.
        snapshot = os.path.join(tmp, "audit.o")
        with open(snapshot, "wb") as f:
            f.write(bin_bytes)

        # 8. Decode EVERY function in `order` and enforce 100% `.text` executable-byte coverage.
        sym_by_name = dict(local_funcs)
        sym_by_name[exp_sym] = exp
        spans = []
        for fn_sym in order:
            try:
                if target == "arm64":
                    rows = arm64_obj.read(snapshot, fn_sym)
                else:
                    rows, _ = kdecode.read(snapshot, fn_sym, 0, 0)
            except BaseException as exc:
                errors.append(f"instruction decode failed for `{fn_sym}`: {exc}")
                return res
            if not rows:
                errors.append(f"no instructions decoded for `{fn_sym}`")
                return res
            if rows[0][0] != 0:
                errors.append(f"first decoded instruction of `{fn_sym}` starts at offset {rows[0][0]} != 0")
                return res
            for idx in range(len(rows) - 1):
                if rows[idx][1] != rows[idx + 1][0]:
                    errors.append(
                        f"gap in decoded `.text` of `{fn_sym}` between bytes {rows[idx][1]} and {rows[idx + 1][0]}"
                    )
                    return res
            start = sym_by_name[fn_sym]["value"]
            span_len = rows[-1][1]
            end = start + span_len
            if end > len(text_bytes):
                errors.append(f"decoded span of `{fn_sym}` ({start}..{end}) extends past `.text` ({len(text_bytes)})")
                return res
            if sym_by_name[fn_sym]["size"] and sym_by_name[fn_sym]["size"] < span_len:
                errors.append(
                    f"symbol `{fn_sym}` size {sym_by_name[fn_sym]['size']} is smaller than decoded span {span_len}"
                )
                return res
            spans.append((start, end, fn_sym, rows))

        spans.sort(key=lambda item: (item[0], -item[1]))
        if spans[0][0] != 0:
            errors.append(f"first function `{spans[0][2]}` starts at `.text` offset {spans[0][0]} != 0 (extra leading bytes)")
            return res

        covered_end = 0
        covered_insn_starts = set()
        for start, end, fn_sym, rows in spans:
            if start >= covered_end:
                gap = text_bytes[covered_end:start]
                if not _is_pure_nop_pad(gap, target):
                    errors.append(
                        f"extra non-NOP bytes in `.text` between offset {covered_end} and `{fn_sym}` ({start}): "
                        f"{len(gap)} bytes ({gap[:16].hex()})"
                    )
                    return res
                for a, _, _ in rows:
                    covered_insn_starts.add(start + a)
                covered_end = end
            else:
                # Shared-tail secondary entry point (e.g. `p32` inside `k32`): must begin at a decoded
                # instruction boundary inside the enclosing span and end at the exact same address.
                if start not in covered_insn_starts or end != covered_end:
                    errors.append(
                        f"overlapping `.text` span for `{fn_sym}` ({start}..{end}) does not share an instruction-aligned tail (covered_end={covered_end})"
                    )
                    return res

        tail = text_bytes[covered_end:]
        if not _is_pure_nop_pad(tail, target):
            errors.append(
                f"extra trailing executable bytes in `.text` after offset {covered_end}: "
                f"{len(tail)} bytes ({tail[:16].hex()})"
            )
            return res

        res["coverage"] = {
            "functions": len(order),
            "local_helpers": len(order) - 1,
            "instructions": len(covered_insn_starts),
            "code_bytes": covered_end,
            "text_bytes": len(text_bytes),
            "exported_symbols": 1,
            "extra_exec_sections": 0,
            "hooks": 0,
            "undef_symbols": 0,
        }

        # 9. Invoke the selected verifier(s) on ALL functions in topological order!
        run_lean = verifier in ("odeverify", "both")
        run_v2 = verifier in ("verify2", "both")
        lean_bin = None
        v2_cmd = None
        if run_lean:
            try:
                lean_bin = _find_odeverify(verify_bin)
            except FileNotFoundError as exc:
                errors.append(str(exc))
                return res
        if run_v2:
            try:
                v2_cmd = _find_verify2(verify2_script)
            except FileNotFoundError as exc:
                errors.append(str(exc))
                return res

        stmt_path = os.path.join(tmp, "audit.statement")
        try:
            stmt_lines = statement.statement(combined_spec, [(snapshot, s) for s in order])
            statement.write_records(stmt_path, stmt_lines)
        except BaseException as exc:
            errors.append(f"statement build failed: {exc}")
            return res
        verify_proof_path = os.path.join(tmp, "audit.proof")
        with open(verify_proof_path, "wb") as pf:
            pf.write(raw_proof)
        table_path = statement.table_of(stmt_lines)
        cmds = []
        if run_lean:
            cmds.append(("odeverify", [lean_bin, table_path, stmt_path, verify_proof_path]))
        if run_v2:
            cmds.append(("verify2", v2_cmd + [table_path, stmt_path, verify_proof_path]))
        verifiers_out = {}
        for vname, cmd in cmds:
            proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            out_txt = (proc.stdout + proc.stderr).strip()
            ok = (proc.returncode == 0) and out_txt.startswith("shown")
            verifiers_out[vname] = {"ok": ok, "returncode": proc.returncode, "output": out_txt}
            if not ok:
                errors.append(f"{vname} refused (rc={proc.returncode}): {out_txt}")
        res["verifiers"] = verifiers_out
        if len(verifiers_out) == 1:
            res["verifier_output"] = next(iter(verifiers_out.values()))["output"]
        else:
            res["verifier_output"] = " | ".join(
                f"{k}: {v['output']}" for k, v in verifiers_out.items()
            )
        if errors:
            return res

    res["verdict"] = "shown"
    return res


_AUDIT_MODE_LABELS = {
    "match_expected": "match independently expected contract",
    "review_embedded": "review embedded contract (--show-contract; no independent --expect-contract supplied)",
    "validate_embedded": "validate embedded contract (no independent --expect-contract supplied)",
}


def format_audit_report(res, show_contract=False, glossary=None):
    """Format a clean auditor-facing report matching `docs/ODE-FOR-AUDITORS.md`."""
    lines = [f"BINARY:   {res.get('binary', '?')}"]
    mode = res.get("audit_mode")
    if mode == "validate_embedded" and show_contract:
        mode = "review_embedded"
    if mode:
        lines.append(f"  AUDIT MODE:        {_AUDIT_MODE_LABELS.get(mode, mode)}")
    if res.get("target"):
        lines.append(f"  TARGET:            {res['target']}")
    if res.get("abi"):
        lines.append(f"  ABI:               {res['abi']}")
    if res.get("binary_b32"):
        lines.append(f"  BLAKE3(binary):    {res['binary_b32']}")
    if res.get("contract_b32"):
        lines.append(f"  BLAKE3(contract):  {res['contract_b32']}  ({res.get('contract_source', '')})")
    if res.get("symbol"):
        lines.append(f"  SYMBOL:            {res['symbol']}")
    obs = res.get("obligations") or {}
    if obs:
        reqs = obs.get("requires") or []
        req_n = obs.get("requires_count", len(reqs))
        if req_n == 0:
            req_s = "0"
        else:
            joined_reqs = "; ".join(reqs)
            if reqs and len(reqs) <= 3 and len(joined_reqs) <= 80:
                req_s = f"{req_n} ({joined_reqs})"
            else:
                req_s = f"{req_n} (inspect via --show-contract)"
        needs_s = ", ".join(obs["needs"]) if obs.get("needs") else "none"
        lines.append(
            f"  OBLIGATIONS:       requires={req_s}, needs={needs_s}, stack={obs.get('stack', '0')}"
        )
        lines.append(
            f"  TRACE POLICY:      {obs.get('trace', 'nothing')}"
        )
    cov = res.get("coverage") or {}
    if cov:
        n_fn = cov["functions"]
        n_loc = cov.get("local_helpers", 0)
        fn_desc = (
            f"{n_fn} functions (1 exported, {n_loc} local)"
            if n_loc
            else f"{n_fn} function"
        )
        lines.append(
            f"  COVERAGE:          100% of .text "
            f"({fn_desc}, {cov['instructions']} instructions, "
            f"{cov['code_bytes']}/{cov['text_bytes']} B; "
            f"{cov['exported_symbols']} exported symbol, "
            f"{cov.get('extra_exec_sections', 0)} extra exec sections, "
            f"{cov['hooks']} hooks, {cov.get('undef_symbols', 0)} external undefs)"
        )
    if "proof_bytes" in res:
        lines.append(f"  PROOF:             {res['proof_bytes']} B in {PROOF_SECTION}")
    if res.get("front_end"):
        lines.append(f"  FRONT END:         {res['front_end']}")
    if res.get("verifiers"):
        v_parts = [
            f"{k} ({'shown' if v.get('ok') else 'refused'})"
            for k, v in res["verifiers"].items()
        ]
        lines.append(f"  VERIFIERS:         {', '.join(v_parts)}")
    lines.append(f"  VERDICT:           {res['verdict']}")
    for err in res.get("errors") or ():
        lines.append(f"  ERROR:             {err}")
    if show_contract and res.get("canonical_ocl"):
        lines.append("")
        if glossary:
            lines.append("--- CONTRACT (rendered with local glossary; hash is of canonical form) ---")
            lines.append(ode_canon.render_with_glossary(res["canonical_ocl"], glossary).rstrip())
        else:
            lines.append("--- CANONICAL CONTRACT (.ocl) ---")
            lines.append(res["canonical_ocl"].rstrip())
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Hash-bound builder (`ode_tool.py pack`) & multi-object bundler
# ---------------------------------------------------------------------------

def _map_places_text(pl_text, canon_glossary, orig_sym, new_sym, is_export, extra_top_map=None):
    """Remap specification definition (and, for export, parameter) names inside loop place hints.

    Avoids alpha-capture when a loop's local `name X = REG` variable has the same name as a
    canonical target name (such as `a0..a3`, `f0..`, `C0..`) or an original mapped identifier.
    """
    if not pl_text:
        return ""
    import re as _re
    inv_map = {}
    for can, orig in canon_glossary.items():
        if can == "contract" or "." in can:
            continue
        if is_export or can[0] in ("C", "f", "s", "L"):
            inv_map[orig] = can
    if is_export:
        for can, orig in canon_glossary.items():
            if can != "contract" and "." not in can and can.startswith("a") and can[1:].isdigit():
                inv_map.setdefault(f"{orig}_len", f"{can}_len")
    if extra_top_map:
        for orig, can in extra_top_map.items():
            if "." not in orig and orig not in inv_map:
                inv_map[orig] = can
    inv_map[orig_sym] = new_sym
    if not inv_map:
        return pl_text

    # Collect local `place` binder names (`name VAR = REG` and `slot VAR = OFF`).
    name_line_re = _re.compile(r"^(\s*(?:name|slot)\s+)([A-Za-z_][A-Za-z_0-9]*)(\s*=\s*.*)$")
    local_names = []
    for line in pl_text.splitlines():
        m = name_line_re.match(line)
        if m and m.group(2) not in local_names:
            local_names.append(m.group(2))

    # Alpha-rename any local binder that collides with a canonical output name or mapped key.
    reserved = set(local_names) | set(inv_map.keys()) | set(inv_map.values())
    local_rename = {}
    fresh_idx = 0
    for v in local_names:
        if v in inv_map or v in inv_map.values():
            while f"ode_p{fresh_idx}" in reserved:
                fresh_idx += 1
            fresh = f"ode_p{fresh_idx}"
            fresh_idx += 1
            local_rename[v] = fresh
            reserved.add(fresh)

    # Single-pass simultaneous substitution per line (the register or offset on the right stays as it is).
    local_set = set(local_names)
    all_keys = sorted(set(inv_map.keys()) | set(local_rename.keys()) | local_set, key=len, reverse=True)
    pat = _re.compile(r"\b(" + "|".join(_re.escape(k) for k in all_keys) + r")\b")

    def subst_expr(s):
        def repl(m):
            tok = m.group(1)
            if tok in local_rename:
                return local_rename[tok]
            if tok in local_set:
                return tok
            return inv_map.get(tok, tok)
        return pat.sub(repl, s)

    out_lines = []
    for line in pl_text.splitlines():
        m = name_line_re.match(line)
        if m:
            v = m.group(2)
            out_lines.append(f"{m.group(1)}{local_rename.get(v, v)}{m.group(3)}")
        elif line.lstrip().startswith(("keep ", "keep_slot ", "keep_vec ", "at ")):
            out_lines.append(line)
        else:
            out_lines.append(subst_expr(line))
    return "\n".join(out_lines) + ("\n" if pl_text.endswith("\n") else "")


class PackProofError(SystemExit):
    """Structured prover refusal raised by `pack_verified` / `pack_bundle`, preserving exact
    original function name, bytecode offset, compile `line_map`, contract, and spec text."""

    def __init__(self, message, *, fn_sym=None, pc=None, reason="", info=None,
                 contract=None, spec_text=None, target="x86_64", extra_note="", also_failures=()):
        super().__init__(message)
        self.fn_sym = fn_sym
        self.pc = pc
        self.reason = reason
        self.info = info
        self.contract = contract
        self.spec_text = spec_text
        self.target = target
        self.extra_note = extra_note
        self.also_failures = list(also_failures)


def _count_cond_splits(info):
    """Count conditional branch / cmov / csel instructions in a compiled function `info`."""
    if not info:
        return 0
    lmap = info.get("line_map") or ()
    items = lmap.values() if isinstance(lmap, dict) else lmap
    cnt = 0
    for item in items:
        if isinstance(item, dict):
            txt = (item.get("asm") or "").strip().lower()
        elif isinstance(item, (list, tuple)) and len(item) > 2:
            txt = (item[2] or "").strip().lower()
        else:
            txt = ""
        if txt.startswith(("cmov", "csel", "b.", "cbz ", "cbnz ", "je ", "jne ", "jb ", "jbe ", "ja ", "jae ", "jl ", "jle ", "jg ", "jge ")):
            cnt += 1
    return cnt


def _prefilter_concrete(compiled_by_sym, export_sym, full_spec_text, target, orig_order=None):
    """Fast (~50 ms) concrete counterexample pre-filter across entry and all reachable helpers
    before running the symbolic prover. Checks entry first (preserving caller-attributed diagnostics),
    then every reachable helper in `orig_order`, reporting all concretely failing functions."""
    if os.environ.get("ODE_PREFILTER", "1") == "0":
        return
    if not compiled_by_sym or export_sym not in compiled_by_sym:
        return
    try:
        import estimate, refute_conc
        tgt = "x86_64" if target in ("x86-64", "x86_64") else "arm64"
        sp = ode.Spec(full_spec_text)
        progs = {}
        for sym, info in compiled_by_sym.items():
            elf = info.get("elf")
            if not elf:
                continue
            with tempfile.NamedTemporaryFile(suffix=".o", delete=False) as tf:
                tf.write(elf)
                tpath = tf.name
            try:
                _, progs[sym] = estimate.decode_object(tpath, sym, tgt)
            finally:
                try:
                    os.unlink(tpath)
                except OSError:
                    pass
        if export_sym not in progs:
            return
        lines = {sym: compiled_by_sym[sym]["line_map"] for sym in progs}
        check_order = [export_sym]
        for s_nm in (orig_order or ()):
            if s_nm != export_sym and s_nm in progs and s_nm not in check_order:
                check_order.append(s_nm)
        failing = []
        for sym in check_order:
            c = sp.contracts.get(sym)
            if not c:
                continue
            if sym == export_sym and c.get("calling"):
                continue
            try:
                ref = refute_conc.refute_function(
                    progs, sym, full_spec_text, tgt,
                    cases=(16 if sym == export_sym else 32), line_maps=lines,
                )
            except Exception:
                continue
            if ref.get("status") == "FALSE":
                failing.append((sym, c, ref))
    except Exception:
        # Never block verification if concrete pre-filter cannot simulate a construct (e.g. vector/custom).
        return
    if not failing:
        return
    sym0, c0, ref0 = failing[0]
    # the counterexample, and for code that moves words through vector registers where each went
    note = [refute_conc.format_refutation(ref0, sym0)] + refute_conc.lane_trace(
        progs, sym0, full_spec_text, tgt, lines, numbers=ref0["numbers"])
    also = []
    for sym_i, c_i, ref_i in failing[1:]:
        also.append({
            "fn_sym": sym_i,
            "pc": None,
            "reason": f"refused with a proof: concrete execution disagrees with contract ({ref_i['reason']})",
            "info": compiled_by_sym.get(sym_i),
            "contract": c_i,
        })
    raise PackProofError(
        f"refused with a proof in {sym0}: {ref0['reason']}",
        fn_sym=sym0, pc=None,
        reason=f"refused with a proof: concrete execution disagrees with contract ({ref0['reason']})",
        info=compiled_by_sym.get(sym0), contract=c0, spec_text=full_spec_text,
        target=target, extra_note="\n".join(note), also_failures=also,
    )


def _raise_pack_proof_error(exc, stmt_path, proof_path, inv_rename, compiled_by_sym, full_spec_text, target, def_rename=None):
    """Locate the exact failing function & PC while `stmt_path` is still on disk and raise `PackProofError`."""
    import prove
    msg = str(exc)
    if "prover resource limit reached" in msg or "symbolic state grew past" in msg:
        m_pc = re.search(r"(?m)^at \+(\d+)\b", msg)
        m_fn = re.search(r"(?m)^in (\S+)\b", msg)
        pc = int(m_pc.group(1)) if m_pc else None
        can_sym = m_fn.group(1) if m_fn else None
        loc_msg = msg
    elif stmt_path and os.path.exists(stmt_path):
        m_fail = re.search(r"no proof of (\S+) found", msg)
        only_sym = m_fail.group(1) if m_fail else None
        pc, can_sym, loc_msg = prove.locate(stmt_path, proof_path, only_fn=only_sym)
        if (loc_msg or "").strip().startswith("shown") or (only_sym and can_sym is None):
            m_in = re.search(r"(?m)^in (\S+)\b", msg)
            pc, can_sym, loc_msg = None, (only_sym or (m_in.group(1) if m_in else None)), msg
    else:
        pc, can_sym, loc_msg = None, None, msg
    orig_sym = inv_rename.get(can_sym, can_sym)
    if orig_sym is None:
        m = re.search(r"no proof of (\S+) found", msg)
        if m:
            orig_sym = inv_rename.get(m.group(1), m.group(1))
    reason = loc_msg or msg
    sym_map = {}
    if def_rename:
        sym_map.update({k: v for k, v in def_rename.items() if k and v and k != v})
    if inv_rename:
        sym_map.update({k: v for k, v in inv_rename.items() if k and v and k != v})
    if sym_map and reason:
        def _demangle_syms(txt):
            # Replace canonical helper/export symbols (`h0`, ..., `ode_<52>`) and spec `def` names (`f0`, `f7`, ...).
            keys = sorted(sym_map.keys(), key=len, reverse=True)
            if not keys:
                return txt
            pat = re.compile(r"\b(" + "|".join(re.escape(k) for k in keys) + r")\b")
            return pat.sub(lambda m: sym_map[m.group(1)], txt)
        reason = _demangle_syms(reason)
    else:
        _demangle_syms = lambda txt: txt
    info = compiled_by_sym.get(orig_sym) if (compiled_by_sym and orig_sym) else None
    contract = None
    if full_spec_text and orig_sym:
        try:
            sp = ode.Spec(full_spec_text)
            contract = sp.contracts.get(orig_sym)
        except Exception:
            contract = None
    extra_note = ""
    if "search budget exceeded" in msg:
        mq = re.search(r"\(search budget exceeded[^)]*\)", msg)
        q_str = mq.group(0) if mq else "(search budget exceeded)"
        q_str = re.sub(r";\s*set ODE_PROVE_MAX_ASKS/ODE_PROVE_MAX_LIVES to raise", "", q_str)
        n_splits = _count_cond_splits(info)
        if n_splits >= 6:
            extra_note = (
                f"NOTE: prover {q_str} ({n_splits} branch/select splits in `{orig_sym}`); last open obligation above (not a counterexample). "
                f"Many `select`s or branches one after another in one function multiply the paths the proof goes through: "
                f"move repeated per-element checks into a small helper `fn` with its own `ensures` contract "
                f"(Ode's fast calling convention keeps helper calls cheap), or insert a `join invariant ...` merge point. "
                f"For 0/1 validity flags, prefer bitwise `ok := ok & flag` or `bad := bad | err` "
                f"(1 instruction, 0 path splits) over chained `select`."
            )
        else:
            extra_note = (
                f"NOTE: prover {q_str}; last open obligation above (not a counterexample). "
                f"Inspect the open obligation above — add the missing loop `invariant` or factor a repeated step "
                f"into a helper `fn` with its own `ensures` contract."
            )
    elif prove.BOTH_SEARCHES in msg:
        # (what the quick search's note says of helping the proof; the offer to search longer has been taken)
        n_splits = _count_cond_splits(info)
        split_msg = f" ({n_splits} branch/select splits in `{orig_sym}` multiply proof paths)" if n_splits >= 6 else ""
        bitop_tip = (
            "\n  For 0/1 validity flags, prefer bitwise `ok := ok & flag` or `bad := bad | err` "
            "(1 instruction, 0 path splits) over chained `select`."
            if n_splits >= 6 else ""
        )
        extra_note = (
            f"NOTE: the prover's quick search stopped early, and its long search found no proof either{split_msg}.\n"
            "What did you mean here, and how should I prove this step?\n"
            "  If the code or loop invariant needs help: add the missing bound/equation to `invariant`, "
            "insert a `join invariant ...` merge point, or move repeated checks into a small helper `fn` "
            f"whose contract has `ensures result == ...` for the specification's `spec fn`.{bitop_tip}"
        )
    elif reason.lstrip().startswith("need "):
        n_splits = _count_cond_splits(info)
        if n_splits >= 6:
            extra_note = (
                f"NOTE: {n_splits} branch/select splits in `{orig_sym}` multiply proof paths.\n"
                "What did you mean here, and how should I prove this step?\n"
                "  If the code or loop invariant needs help: add the missing bound/equation to `invariant`, "
                "insert a `join invariant ...` merge point, or move repeated checks into a small helper `fn` "
                "whose contract has `ensures result == ...` for the specification's `spec fn`."
            )
    also_out = []
    sp_all = None
    if full_spec_text and getattr(exc, "also", None):
        try:
            sp_all = ode.Spec(full_spec_text)
        except Exception:
            sp_all = None
    for item in getattr(exc, "also", ()) or ():
        o_sym = inv_rename.get(item["can_sym"], item["can_sym"])
        also_out.append({
            "fn_sym": o_sym,
            "pc": item["pc"],
            "reason": _demangle_syms(item["reason"]) if item.get("reason") else item["reason"],
            "info": compiled_by_sym.get(o_sym) if compiled_by_sym else None,
            "contract": sp_all.contracts.get(o_sym) if sp_all else None,
        })
    raise PackProofError(
        msg, fn_sym=orig_sym, pc=pc, reason=reason, info=info,
        contract=contract, spec_text=full_spec_text, target=target, extra_note=extra_note,
        also_failures=also_out,
    ) from exc


_UNSET = object()


def _publish_library(obj, evidence, canon, out_obj, glossary_out, verify_bin, verifier, verify2_script):
    """Publish only the complete object, after auditing the bytes to be delivered."""
    library = append_elf_section(obj, PROOF_SECTION, evidence)
    out_obj = os.fspath(out_obj)
    if os.path.lexists(out_obj) and not os.path.isfile(out_obj):
        raise ValueError("the output object must be a regular file")
    if glossary_out and (os.path.realpath(out_obj) == os.path.realpath(glossary_out) or
                         (os.path.exists(out_obj) and os.path.exists(glossary_out)
                          and os.path.samefile(out_obj, glossary_out))):
        raise ValueError("object and glossary need distinct output paths")
    parent = os.path.dirname(os.path.abspath(out_obj))
    os.makedirs(parent, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent, prefix=".ode-pack-") as tmp:
        candidate = os.path.join(tmp, "library.o")
        with open(candidate, "wb") as f:
            f.write(library)
        result = audit_binary(candidate, expect_contract=canon["contract_id"], verify_bin=verify_bin,
                              verifier=verifier, verify2_script=verify2_script)
        result["binary"] = out_obj
        result["glossary"] = canon["glossary"]
        if result["verdict"] == "shown":
            if glossary_out:
                os.makedirs(os.path.dirname(os.path.abspath(glossary_out)), exist_ok=True)
                with open(glossary_out, "w", encoding="utf-8") as f:
                    json.dump({k: canon[k] for k in ("contract_id", "glossary")}, f, indent=2, sort_keys=True)
                    f.write("\n")
            os.replace(candidate, out_obj)
        return result


def _unit_proofs(unit_elfs):
    """Only a fresh compiler input may need proof discovery. Imported units
    bring one complete set of records under their own function names."""
    import ode_lib
    proofs = {}
    for data in unit_elfs:
        elf = parse_elf64(data)
        if PROOF_SECTION not in elf["by_name"] and ".ode.ocl" not in elf["by_name"]:
            continue
        order, _, raw = split_proof_bundle(embedded_proof(elf))
        blocks = ode_lib.proof_blocks(raw)
        names = {s["name"] for s in elf["symbols"] if s["type"] == STT_FUNC and s["shndx"]}
        if not names or set(blocks) != names or (order is not None and order != list(blocks)):
            raise ValueError("input .ode.proof is missing a function or includes another section")
        if proofs.keys() & blocks.keys():
            raise ValueError("multiple input proofs for one function")
        proofs.update(blocks)
    return proofs


def pack_bundle(
    unit_elfs,
    orig_order,
    export_orig_sym,
    full_spec_text,
    out_obj,
    *,
    places_by_sym=None,
    glossary_out=None,
    verify_bin=None,
    compiled_by_sym=None,
    verifier="odeverify",
    verify2_script=None,
    contract_name=_UNSET,
    prebuilt_const_names=(),
    search=None,
):
    """Pack a pre-compiled single- or multi-function set of relocatable ELF64 `.o` blobs into one
    proof-carrying library and run Bob's full `audit_binary`.

    - `orig_order`: topological list of original symbol names ending in `export_orig_sym`.
    - Reuse records in the input objects' .ode.proof sections after renaming.
      Audit the resulting library in full, including every reused record.
    """
    if search is not None:
        search.clear()  # Packing can stop before proof discovery starts.
    if not orig_order or orig_order[-1] != export_orig_sym:
        raise ValueError(f"orig_order must end with exported symbol `{export_orig_sym}`")
    target = parse_elf64(unit_elfs[0])["target"]
    cname = export_orig_sym if contract_name is _UNSET else contract_name
    canon = ode_canon.canonicalize(full_spec_text, contract_name=cname)
    hash_sym = canon["symbol"]

    rename_map = {}
    helper_rename = {}
    for idx, orig in enumerate(orig_order[:-1]):
        hnm = f"h{idx}"
        rename_map[orig] = hnm
        helper_rename[orig] = hnm
    rename_map[export_orig_sym] = hash_sym
    new_order = [rename_map[s] for s in orig_order]

    obj_bytes = merge_elf_objects(
        unit_elfs, target, rename_map, hash_sym,
        embedded_ocl_bytes=canon["canonical"].encode("utf-8"),
    )

    bound_spec = ode_canon.bind_symbol(canon["canonical"], hash_sym)
    helper_spec, top_map = ode_canon.build_helper_spec(
        full_spec_text, export_orig_sym, helper_rename, canon,
        extra_place_texts=(places_by_sym or {}).values(),
    )
    # Validate disjointness via `ode.with_proof` immediately.
    if helper_spec.strip():
        ode.with_proof(bound_spec, helper_spec)
    combined_spec = bound_spec + ("\n" + helper_spec if helper_spec else "")

    prebuilt_proofs = _unit_proofs(unit_elfs)
    if set(prebuilt_proofs) == set(orig_order):
        orig_lines = [line for name in orig_order for line in ["for " + name, *prebuilt_proofs[name]]]
        export_param_map = {}
        for can, orig in canon["glossary"].items():
            if can != "contract" and "." not in can and can[0] == "a":
                export_param_map[orig] = can
        for can, orig in canon["glossary"].items():
            if can != "contract" and "." not in can and can[0] == "a":
                export_param_map.setdefault(f"{orig}_len", f"{can}_len")
        raw_proof = statement.record_text(ode_canon.remap_proof_lines(
            orig_lines, rename_map, top_map, export_orig_sym, export_param_map,
        ))
    else:
        with tempfile.TemporaryDirectory(prefix="ode_bundle_") as tmp:
            input_obj = os.path.join(tmp, "input.o")
            with open(input_obj, "wb") as f:
                f.write(obj_bytes)
            places_by_sym = places_by_sym or {}
            prove_items = []
            for orig in orig_order:
                new_nm = rename_map[orig]
                pl = _map_places_text(
                    places_by_sym.get(orig, ""), canon["glossary"], orig, new_nm, orig == export_orig_sym,
                    extra_top_map=top_map,
                )
                prove_items.append((input_obj, new_nm, pl))
            inv_rename = {v: k for k, v in rename_map.items()}
            def_rename = {
                can: orig for can, orig in canon["glossary"].items()
                if isinstance(orig, str) and can != "contract" and "." not in can and not re.fullmatch(r"a\d+", can)
            }
            for orig_d, can_d in (top_map or {}).items():
                if isinstance(can_d, str) and can_d != orig_d:
                    def_rename.setdefault(can_d, orig_d)
            # Validate every function's contract and ELF statement upfront BEFORE concrete simulation
            # or proving helper #1 so invalid `requires`/`ensures`/`disjoint` fail immediately.
            try:
                ordered_fns = statement.ordered([(obj, sym) for obj, sym, _ in prove_items])
                stmt_lines = statement.statement(combined_spec, ordered_fns)
            except SystemExit as exc:
                _raise_pack_proof_error(
                    exc, "", "", inv_rename, compiled_by_sym, full_spec_text, target, def_rename=def_rename,
                )
            except Exception as exc:
                if type(exc).__name__ == "Stop":
                    raise SystemExit(f"ode: decode error in `{export_orig_sym}`: {exc} (missing `ret` or empty body?)") from exc
                raise
            _prefilter_concrete(
                compiled_by_sym, export_orig_sym, full_spec_text, target,
                orig_order=(orig_order if len(orig_order) > 1 else None),
            )
            mapped_prebuilt = None
            if prebuilt_proofs:
                import ode_lib
                mapped_prebuilt = {}
                for orig_s, pb_lines in prebuilt_proofs.items():
                    if orig_s in rename_map:
                        mapped_prebuilt[rename_map[orig_s]] = ode_lib.remap_proof_lines_for_top(
                            pb_lines, top_map, const_names=prebuilt_const_names,
                        )
            import prove
            stmt_path = os.path.join(tmp, "bundle.statement")
            raw_path = os.path.join(tmp, "bundle.raw.proof")
            try:
                prove.prove(
                    combined_spec, prove_items, stmt_path, raw_path,
                    collect_all=(len(orig_order) > 1),
                    stmt_lines=stmt_lines,
                    prebuilt_proofs=mapped_prebuilt,
                    search=search,
                )
            except SystemExit as exc:
                _raise_pack_proof_error(
                    exc, stmt_path, raw_path, inv_rename, compiled_by_sym, full_spec_text, target,
                    def_rename=def_rename,
                )
            except Exception as exc:
                if type(exc).__name__ == "Stop":
                    raise SystemExit(f"ode: decode error in `{export_orig_sym}`: {exc} (missing `ret` or empty body?)") from exc
                raise
            finally:
                if search is not None:
                    for symbol, entry in search.items():
                        entry['function'] = inv_rename.get(symbol, symbol)
            with open(raw_path, "r", encoding="utf-8", newline="") as rf:
                raw_proof = rf.read()

    evidence = format_proof_bundle(new_order, helper_spec, raw_proof).encode("utf-8")
    audit_res = _publish_library(obj_bytes, evidence, canon, out_obj, glossary_out,
                                 verify_bin, verifier, verify2_script)
    if helper_rename or len(orig_order) > 1:
        audit_res["helper_map"] = helper_rename
    return audit_res


def pack_verified(
    source_path,
    out_obj,
    *,
    fn_name=None,
    target=None,
    glossary_out=None,
    verify_bin=None,
    proof_from=None,
    c_abi=False,
    parsed_override=None,
    stores=(),
    verifier="odeverify",
    verify2_script=None,
    search=None,
):
    """Compile Ode 2.0 `.ode`, bind symbol to `ode_<52-char-b32>`, embed `.ode.ocl`, prove, and audit.

    Refuses contractless functions loudly. When `c_abi=True`, forces pure C ABI on the exported
    entry function for C/Rust FFI callers while all Ode-to-Ode calls keep Ode's fast calling
    convention. If `proof_from` is given, use the complete certificate in that
    object instead of proving, even for a single function. If supplied, the `search`
    dictionary receives only this invocation's attempts, even on early failure.
    """
    if search is not None:
        search.clear()
    import odec, ode_unified
    src_text = odec.read_source(source_path)
    parsed = parsed_override if parsed_override is not None else ode_unified.parse_unified(
        src_text, source_path, c_abi_fn=(fn_name if c_abi else None),
        stores=stores, target=target, verifier=verifier,
    )
    arch, _, _, fns = odec.source(src_text, source_path, target=target, parsed=parsed, stores=stores)
    if not fns:
        raise ValueError(f"{source_path}: no `fn` found for target {target!r}")
    chosen_fn = fn_name or fns[-1][0]
    fn_rec = parsed["fns_by_name"].get(chosen_fn)
    if fn_rec is None:
        have = ", ".join(f["name"] for f in parsed["fns"])
        raise ValueError(f"{source_path}: function `{chosen_fn}` not found (have: {have})")
    use_target = target or arch
    impl = ode_unified._select_impl(fn_rec, use_target, source_path)
    if impl is not None and impl["calling_text"] is not None:
        raise ValueError(
            f"{source_path}: exported C-ABI function `{chosen_fn}` cannot declare custom `calling {{ ... }}`"
        )

    # Build symbol -> fn_name map and compile reachable local callees in topological order.
    sym_to_fn = {f["symbol"]: f["name"] for f in parsed["fns"]}
    compiled = {}
    compiled_libs = {}
    topo_fns = []
    visiting = set()
    visited = set()

    src_lines_raw = src_text.splitlines()

    def visit(name):
        if name in visited or name in visiting:
            return
        visiting.add(name)
        rec_n = parsed["fns_by_name"].get(name)
        if rec_n is not None and rec_n.get("compiled_lib") is not None:
            compiled_libs[name] = rec_n["compiled_lib"]
            visiting.remove(name)
            visited.add(name)
            topo_fns.append(name)
            return
        inf = odec.compile_info(source_path, name, target=use_target, parsed=parsed)
        impl_n = ode_unified._select_impl(rec_n, use_target, source_path) if rec_n else None
        if impl_n and impl_n.get("hl_meta"):
            hm = impl_n["hl_meta"]
            inf["hl_meta"] = hm
            lnos = hm.get("line_nos") or ()
            first_l = impl_n.get("first_line", 1)
            for row in inf.get("line_map") or ():
                aidx = row["line"] - first_l
                if 0 <= aidx < len(lnos):
                    hl_lno = lnos[aidx]
                    row["line"] = hl_lno
                    if 1 <= hl_lno <= len(src_lines_raw):
                        row["hl_src"] = src_lines_raw[hl_lno - 1].rstrip()
        compiled[name] = inf
        for csym in _called_symbols(inf["elf"]):
            if csym == inf["symbol"]:
                continue  # direct self-recursion
            if csym not in sym_to_fn:
                pretty = (parsed.get("pretty_names") or {}).get(csym, csym)
                spec_defs = set()
                for raw_def in parsed.get("spec_defs") or ():
                    dm = re.match(r"^\s*spec\s+fn\s+([A-Za-z_]\w*)\b", raw_def or "")
                    if dm:
                        spec_defs.add(dm.group(1))
                if csym in spec_defs:
                    raise ValueError(
                        f"{source_path}: `{name}` calls `{pretty}`, which is a specification `spec fn`: the code calls "
                        f"only `fn`s. Write a `fn` that computes it, with a contract that `ensures result == {pretty}(...)`, "
                        f"and call that"
                    )
                raise ValueError(
                    f"{source_path}: `{name}` calls `{pretty}`, which is not defined in this `.ode` file"
                )
            visit(sym_to_fn[csym])
        visiting.remove(name)
        visited.add(name)
        topo_fns.append(name)

    visit(chosen_fn)

    if len(topo_fns) > 1 or proof_from is not None:
        full_spec_text, _ = ode_unified.extract_spec(
            parsed, target_key=use_target, fn_name=None, include_calling=True,
            src=source_path, fn_names=topo_fns,
        )
        unit_elfs = []
        orig_order = []
        places_by_sym = {}
        compiled_by_sym = {}
        prebuilt_consts = set()
        for n in topo_fns:
            if n in compiled_libs:
                lib = compiled_libs[n]
                unit_elfs.append(lib["prefixed_elf"])
                orig_order.extend(lib["sym_order"])
                prebuilt_consts.update(lib["const_names"])
                for ls in lib["sym_order"]:
                    places_by_sym[ls] = ""
                    compiled_by_sym[ls] = {"elf": lib["prefixed_elf"], "line_map": []}
            else:
                unit_elfs.append(compiled[n]["elf"])
                sym_n = compiled[n]["symbol"]
                orig_order.append(sym_n)
                places_by_sym[sym_n] = compiled[n].get("places", {}).get(sym_n, "")
                compiled_by_sym[sym_n] = compiled[n]
        if proof_from is not None:
            canon = ode_canon.canonicalize(full_spec_text, contract_name=orig_order[-1])
            hash_sym = canon["symbol"]
            rename_map = {orig: f"h{idx}" for idx, orig in enumerate(orig_order[:-1])}
            rename_map[orig_order[-1]] = hash_sym
            obj_bytes = merge_elf_objects(
                unit_elfs, parse_elf64(unit_elfs[0])["target"], rename_map, hash_sym,
                embedded_ocl_bytes=canon["canonical"].encode("utf-8"),
            )
            return _publish_library(obj_bytes, read_proof(proof_from), canon, out_obj,
                                    glossary_out, verify_bin, verifier, verify2_script)
        return pack_bundle(
            unit_elfs,
            orig_order,
            compiled[chosen_fn]["symbol"],
            full_spec_text,
            out_obj,
            places_by_sym=places_by_sym,
            glossary_out=glossary_out,
            verify_bin=verify_bin,
            compiled_by_sym=compiled_by_sym,
            verifier=verifier,
            verify2_script=verify2_script,
            prebuilt_const_names=prebuilt_consts,
            search=search,
        )

    info = compiled[chosen_fn]
    orig_sym = info["symbol"]
    spec_text, cname = ode_unified.extract_spec(
        parsed, target_key=use_target, fn_name=chosen_fn, include_calling=False, src=source_path
    )

    return pack_bundle(
        [info["elf"]],
        [orig_sym],
        orig_sym,
        spec_text,
        out_obj,
        places_by_sym={orig_sym: info.get("places", {}).get(orig_sym, "")},
        glossary_out=glossary_out,
        verify_bin=verify_bin,
        compiled_by_sym={orig_sym: info},
        verifier=verifier,
        verify2_script=verify2_script,
        contract_name=cname,
        search=search,
    )


# ---------------------------------------------------------------------------
# Concrete specification evaluator (`ode_tool.py spec-test`)
# ---------------------------------------------------------------------------

def run_spec_test(ocl_path, fn_name, raw_args, glossary_path=None, stores=()):
    """Evaluate a `spec fn` inside an Ode 2.0 `.ocl` or `.ode` file on concrete JSON inputs."""
    import ode_unified
    with open(ocl_path, "r", encoding="utf-8") as f:
        text = f.read()
    if ocl_path.endswith(".ocl") or re.search(r"(?m)^contract\b", text):
        if ode_canon.HASH_OCL_RE.fullmatch(os.path.basename(ocl_path)):
            info = ode_canon.canonicalize(text)
            ode_canon.check_ocl_filename(ocl_path, info["contract_id"])
        sp = ode.Spec(text)
    else:
        parsed = ode_unified.parse_unified(text, ocl_path, stores=stores)
        text = "\n\n".join(parsed["spec_defs"]) + "\n"
        sp = ode.Spec(text)
    target_fn = fn_name
    if target_fn not in sp.fns and target_fn not in sp.machines and glossary_path:
        with open(glossary_path, "r", encoding="utf-8") as f:
            gdata = json.load(f)
        g = gdata.get("glossary", gdata)
        inv = {v: k for k, v in g.items()}
        if target_fn in inv:
            target_fn = inv[target_fn]
    parsed_args = [json.loads(a) for a in raw_args]
    return sp.call(ode.Numbers(), target_fn, *parsed_args)
