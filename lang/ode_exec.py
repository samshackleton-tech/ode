"""Link sealed objects and audit the resulting static Linux ELF64 executable.

Recheck every instruction, call target, proof and obligation after placement.
The entry prover lives in ode_exec_prove and is not a dependency here.
"""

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

import ode_audit
import ode_canon
import ode2_parse
import statement
import kdecode
import obj as arm64_obj

ET_EXEC = 2
PT_LOAD = 1
PT_DYNAMIC = 2
PT_INTERP = 3
PT_TLS = 7
PT_GNU_STACK = 0x6474E551

PF_X = 0x1
PF_W = 0x2
PF_R = 0x4

FORBIDDEN_HOOK_TYPES = frozenset({14, 15, 16})                # SHT_INIT_ARRAY, SHT_FINI_ARRAY, SHT_PREINIT_ARRAY
FORBIDDEN_HOOK_NAMES = frozenset({
    ".init", ".fini", ".init_array", ".fini_array", ".preinit_array", ".ctors", ".dtors",
})
FORBIDDEN_HOOK_PREFIXES = (".init_array.", ".fini_array.", ".preinit_array.", ".ctors.", ".dtors.")

PAGE = 4096
LOAD_BASE = 0x400000
M64 = 1 << 64


def _up(n, align):
    align = max(int(align), 1)
    return (n + align - 1) & ~(align - 1)


def _cstr(buf, off):
    if off < 0 or off >= len(buf):
        raise ValueError(f"ELF string offset {off} out of range (len {len(buf)})")
    end = buf.find(b"\x00", off)
    if end < 0:
        raise ValueError(f"unterminated ELF string at offset {off}")
    return buf[off:end].decode("utf-8", errors="replace")


def parse_elf64_exec(data):
    """Parse a little-endian ELF64 static executable (`ET_EXEC = 2`) with program & section headers."""
    if len(data) < 64 or data[:4] != b"\x7fELF":
        raise ValueError("not an ELF binary (missing 0x7fELF header)")
    if data[4] != 2 or data[5] != 1:
        raise ValueError(f"only little-endian ELF64 is supported (class={data[4]}, data={data[5]})")
    (e_type, e_machine, _ver, e_entry, e_phoff, e_shoff, _flags, _ehsize,
     e_phentsize, e_phnum, e_shentsize, e_shnum, e_shstrndx) = struct.unpack_from("<HHIQQQIHHHHHH", data, 16)
    if e_type != ET_EXEC:
        raise ValueError(f"expected static ELF executable (ET_EXEC=2), got e_type={e_type}")
    if e_machine == ode_audit.EM_X86_64:
        target = "x86-64"
    elif e_machine == ode_audit.EM_AARCH64:
        target = "arm64"
    else:
        raise ValueError(f"unsupported ELF machine {e_machine}")
    if e_phentsize != 56 or e_phnum == 0 or e_phoff + e_phentsize * e_phnum > len(data):
        raise ValueError("malformed ELF program header table")
    if e_shentsize != 64 or e_shnum == 0 or e_shoff + e_shentsize * e_shnum > len(data):
        raise ValueError("malformed ELF section header table")
    if e_shstrndx >= e_shnum:
        raise ValueError("malformed ELF shstrtab index")

    phdrs = []
    for i in range(e_phnum):
        off = e_phoff + i * 56
        p_type, p_flags, p_offset, p_vaddr, p_paddr, p_filesz, p_memsz, p_align = struct.unpack_from("<IIQQQQQQ", data, off)
        if p_offset + p_filesz > len(data):
            raise ValueError(f"ELF program header {i} extends past end of file")
        phdrs.append({
            "idx": i, "type": p_type, "flags": p_flags, "offset": p_offset,
            "vaddr": p_vaddr, "paddr": p_paddr, "filesz": p_filesz,
            "memsz": p_memsz, "align": p_align,
        })

    raw_secs = []
    for i in range(e_shnum):
        off = e_shoff + i * 64
        fields = struct.unpack_from("<IIQQQQIIQQ", data, off)
        sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_align, sh_entsize = fields
        if sh_type != 8 and sh_offset + sh_size > len(data):
            raise ValueError(f"ELF section {i} extends past end of file")
        body = b"" if sh_type == 8 else data[sh_offset:sh_offset + sh_size]
        raw_secs.append({
            "idx": i, "sh_name": sh_name, "type": sh_type, "flags": sh_flags,
            "addr": sh_addr, "offset": sh_offset, "size": sh_size,
            "link": sh_link, "info": sh_info, "align": sh_align, "entsize": sh_entsize,
            "body": body,
        })

    shstr_body = raw_secs[e_shstrndx]["body"]
    by_name = {}
    for s in raw_secs:
        s["name"] = _cstr(shstr_body, s["sh_name"]) if s["idx"] != 0 else ""
        if s["name"]:
            by_name.setdefault(s["name"], []).append(s)

    symbols = []
    symtabs = [s for s in raw_secs if s["type"] == ode_audit.SHT_SYMTAB]
    if len(symtabs) != 1:
        raise ValueError(f"expected exactly 1 SHT_SYMTAB in static executable, got {len(symtabs)}")
    st = symtabs[0]
    if st["link"] >= len(raw_secs) or st["size"] % 24 != 0:
        raise ValueError("malformed SHT_SYMTAB in static executable")
    strtab = raw_secs[st["link"]]["body"]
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
        "type": e_type, "machine": e_machine, "target": target, "entry": e_entry,
        "phdrs": phdrs, "sections": raw_secs, "by_name": by_name, "symbols": symbols,
    }


def match_spec_fns_to_carol(lib_ocl_text, carol_ocl_text, private_prefix):
    """Compare closed definitions with the contract canonicalizer, including
    their domains, constants and lexical bindings. Never resolve by spelling.
    When two Carol definitions share the exact same closed canonical shape
    (e.g. identical helper `spec fn`s imported from two modules), disambiguate
    by structural position inside any uniquely-matched caller's canonicalization
    before falling back to an identical-shape representative.
    """
    def shapes(text):
        consts, fns, _ = ode_canon._parse_ocl_ast(text)
        for name in fns:
            c = ode_canon._Canon2(consts, fns, {})
            c.use_fn(name)
            yield name, tuple(c.emitted_consts + c.emitted_fns), dict(c.fn_map)

    head, _ = _extract_carol_defs_ode2(carol_ocl_text)
    by_shape = {}
    carol_maps = {}
    for name, shape, fn_map in shapes(head):
        by_shape.setdefault(shape, []).append(name)
        carol_maps[name] = fn_map
    lib_items = list(shapes(lib_ocl_text))
    # Collect exact structural callee mappings from uniquely-matched callers.
    by_caller = {}
    for name, shape, lib_map in lib_items:
        choices = by_shape.get(shape, [])
        if len(choices) == 1:
            carol_inv = {canon_nm: orig_nm for orig_nm, canon_nm in carol_maps[choices[0]].items()}
            for orig_callee, canon_nm in lib_map.items():
                if canon_nm in carol_inv:
                    by_caller.setdefault(orig_callee, set()).add(carol_inv[canon_nm])
    rename, private = {}, []
    for name, shape, _ in lib_items:
        choices = by_shape.get(shape, [])
        if len(choices) == 1:
            rename[name] = choices[0]
        elif len(choices) > 1:
            aligned = [c for c in choices if c in by_caller.get(name, ())]
            if aligned:
                rename[name] = aligned[0]
            else:
                rename[name] = choices[0]
        else:
            rename[name] = f"{private_prefix}_{name}"
            private.append(name)
    return rename, private


def _rewrite_proof_sections(raw_proof_text, sym_map, def_map):
    records = statement.records(raw_proof_text.encode('utf-8'))
    return statement.record_text(ode_canon.remap_proof_lines(records, sym_map, def_map, None, {})).rstrip('\n')


def parse_exec_contract_params(ocl_bytes):
    """Parse `(stack_bytes, max_stdin_or_none, ensures_rhs_text)` from Carol's `executable { ... }` `.acc`."""
    text = ocl_bytes.decode("utf-8") if isinstance(ocl_bytes, bytes) else ocl_bytes
    m = re.search(r"(?ms)^\s*executable\s*\{(.*?)\}", text)
    if not m:
        raise ValueError("missing `executable { ... }` block in `.acc` contract")
    body = m.group(1)
    sm = re.search(r"(?m)^\s*stack\s*\(\s*(\d+)\s*\)\s*$", body)
    if not sm:
        raise ValueError("missing constant `stack(N)` in `executable { ... }` block")
    stack = int(sm.group(1))
    rm = re.search(r"(?m)^\s*requires\s+stdin\.len\s*<=\s*(\d+)\s*$", body)
    max_stdin = int(rm.group(1)) if rm else None
    em = re.search(r"(?m)^\s*ensures\s+stdout\s*==\s*(.+?)\s*$", body)
    if not em:
        raise ValueError("missing `ensures stdout == ...` in `executable { ... }` block")
    return stack, max_stdin, em.group(1).strip()


def _extract_exec_obligations(ocl_text):
    """Extract display-only `requires`, `needs`, and `stack` summaries from `executable { ... }`."""
    m = re.search(r"(?ms)^\s*executable\s*\{(.*?)\}", ocl_text)
    if not m:
        return {}
    body = m.group(1)
    reqs = [rm.group(1).strip() for rm in re.finditer(r"(?m)^\s*requires\s+(.+)$", body)]
    needs = []
    for nm in re.finditer(r"(?m)^\s*needs\s*\(([^)]*)\)", body):
        for tok in nm.group(1).split(","):
            t = tok.strip()
            if t:
                needs.append(t)
    sm = re.search(r"(?m)^\s*stack\s*\(\s*([^)]+?)\s*\)", body)
    return {
        "requires": reqs,
        "requires_count": len(reqs),
        "needs": needs,
        "stack": sm.group(1).strip() if sm else "0",
        "trace": "Linux read(0)/write(1)/exit_group syscalls only",
    }


def _extract_carol_defs_ode2(carol_ocl_text):
    """Return `(defs_ode2_text, set_of_def_names)` for all `spec fn` and `const` in Carol's `.acc`."""
    head = re.split(r"(?m)^\s*executable\s*\{", carol_ocl_text, maxsplit=1)[0]
    ast = ode2_parse.parse_ode2(head, src="<carol.acc>")
    names = set()
    blocks = []
    for it in ast.items:
        if isinstance(it, (ode2_parse.ConstDecl, ode2_parse.SpecFnDecl)):
            names.add(it.name)
            blocks.append(ode_canon._format_decl_ode2(it))
    return "\n\n".join(blocks), names


def _build_lib_ode2_chunks(lib_ocl_text, helper_spec, exp_sym, sym_map, def_map, priv_defs, idx):
    """Emit renamed private `const`/`spec fn` + pure `contract` Ode 2.0 declarations for one library."""
    combined = (helper_spec.strip() + "\n\n" if helper_spec.strip() else "") + ode_canon.bind_symbol(lib_ocl_text, exp_sym)
    ast = ode2_parse.parse_ode2(combined, src=f"<lib{idx}>")
    top_map = dict(def_map)
    for it in ast.items:
        if isinstance(it, ode2_parse.ConstDecl) and it.name not in top_map:
            top_map[it.name] = f"lib{idx}_{it.name}"
    priv_set = set(priv_defs)
    blocks = []
    seen_defs = set()
    for it in ast.items:
        if isinstance(it, ode2_parse.ConstDecl):
            nm = top_map[it.name]
            if nm not in seen_defs:
                seen_defs.add(nm)
                blocks.append(ode_canon._format_decl_ode2(it, top_map=top_map))
        elif isinstance(it, ode2_parse.SpecFnDecl):
            if it.name in priv_set:
                nm = top_map[it.name]
                if nm not in seen_defs:
                    seen_defs.add(nm)
                    blocks.append(ode_canon._format_decl_ode2(it, top_map=top_map))
        elif isinstance(it, ode2_parse.ContractDecl):
            new_fn = sym_map.get(it.name, it.name)
            blocks.append(ode_canon._format_decl_ode2(it, new_name=new_fn, top_map=top_map))
    return blocks, top_map


def _emit_static_elf64(machine, text_bytes, rodata_bytes, sym_entries, entry_vaddr, ocl_bytes, proof_bytes):
    """Assemble a strict W^X static Linux ELF64 executable (`ET_EXEC`)."""
    hdr_and_phdrs = 64 + 3 * 56
    ro_file_off = _up(hdr_and_phdrs, 64)
    ro_vaddr = LOAD_BASE + ro_file_off
    ro_seg_size = _up(max(ro_file_off + len(rodata_bytes), PAGE), PAGE)
    text_file_off = ro_seg_size
    text_vaddr = LOAD_BASE + ro_seg_size

    blob = bytearray(ro_seg_size)
    if rodata_bytes:
        blob[ro_file_off:ro_file_off + len(rodata_bytes)] = rodata_bytes
    blob += text_bytes

    sec_defs = []
    if rodata_bytes:
        sec_defs.append((".rodata", ode_audit.SHT_PROGBITS, ode_audit.SHF_ALLOC, ro_vaddr, ro_file_off, len(rodata_bytes), 0, 0, 64, 0))
    text_sec_idx = len(sec_defs) + 1
    sec_defs.append((".text", ode_audit.SHT_PROGBITS, ode_audit.SHF_ALLOC | ode_audit.SHF_EXECINSTR, text_vaddr, text_file_off, len(text_bytes), 0, 0, 16, 0))

    strtab = bytearray(b"\x00")
    def add_str(nm):
        if not nm:
            return 0
        off = len(strtab)
        strtab.extend(nm.encode("utf-8") + b"\x00")
        return off

    locals_list = [s for s in sym_entries if not s["global"]]
    globals_list = [s for s in sym_entries if s["global"]]
    syms_buf = bytearray(24)
    for s in locals_list:
        syms_buf += struct.pack("<IBBHQQ", add_str(s["name"]), (ode_audit.STB_LOCAL << 4) | ode_audit.STT_FUNC, 0, text_sec_idx, s["vaddr"], s["size"])
    first_global = len(syms_buf) // 24
    for s in globals_list:
        syms_buf += struct.pack("<IBBHQQ", add_str(s["name"]), (ode_audit.STB_GLOBAL << 4) | ode_audit.STT_FUNC, 0, text_sec_idx, s["vaddr"], s["size"])

    symtab_sec_idx = len(sec_defs) + 1
    strtab_sec_idx = symtab_sec_idx + 1
    shstrtab_sec_idx = strtab_sec_idx + 1

    def append_sec(body, align):
        pad = _up(len(blob), align) - len(blob)
        if pad:
            blob.extend(bytes(pad))
        off = len(blob)
        blob.extend(body)
        return off

    sym_off = append_sec(syms_buf, 8)
    sec_defs.append((".symtab", ode_audit.SHT_SYMTAB, 0, 0, sym_off, len(syms_buf), strtab_sec_idx, first_global, 8, 24))
    str_off = append_sec(strtab, 1)
    sec_defs.append((".strtab", ode_audit.SHT_STRTAB, 0, 0, str_off, len(strtab), 0, 0, 1, 0))

    all_names = [d[0] for d in sec_defs] + [".shstrtab", ode_audit.CONTRACT_SECTION, ode_audit.PROOF_SECTION]
    shstr = bytearray(b"\x00")
    sh_name_off = {}
    for nm in all_names:
        sh_name_off[nm] = len(shstr)
        shstr.extend(nm.encode("utf-8") + b"\x00")

    shstr_off = append_sec(shstr, 1)
    sec_defs.append((".shstrtab", ode_audit.SHT_STRTAB, 0, 0, shstr_off, len(shstr), 0, 0, 1, 0))
    ocl_off = append_sec(ocl_bytes, 1)
    sec_defs.append((ode_audit.CONTRACT_SECTION, ode_audit.SHT_PROGBITS, 0, 0, ocl_off, len(ocl_bytes), 0, 0, 1, 0))
    pf_off = append_sec(proof_bytes, 1)
    sec_defs.append((ode_audit.PROOF_SECTION, ode_audit.SHT_PROGBITS, 0, 0, pf_off, len(proof_bytes), 0, 0, 1, 0))

    pad = _up(len(blob), 8) - len(blob)
    if pad:
        blob.extend(bytes(pad))
    shoff = len(blob)
    blob.extend(bytes(64))
    for (nm, stype, sflags, saddr, soff, ssize, slink, sinfo, salign, sentsz) in sec_defs:
        blob.extend(struct.pack("<IIQQQQIIQQ", sh_name_off[nm], stype, sflags, saddr, soff, ssize, slink, sinfo, salign, sentsz))

    blob[0:64] = (
        b"\x7fELF\x02\x01\x01" + bytes(9)
        + struct.pack("<HHIQQQIHHHHHH", ET_EXEC, machine, 1, entry_vaddr, 64, shoff, 0, 64, 56, 3, 64, len(sec_defs) + 1, shstrtab_sec_idx)
    )
    ph0 = struct.pack("<IIQQQQQQ", PT_LOAD, PF_R, 0, LOAD_BASE, LOAD_BASE, ro_seg_size, ro_seg_size, PAGE)
    ph1 = struct.pack("<IIQQQQQQ", PT_LOAD, PF_R | PF_X, text_file_off, text_vaddr, text_vaddr, len(text_bytes), len(text_bytes), PAGE)
    ph2 = struct.pack("<IIQQQQQQ", PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 0, 16)
    blob[64:64 + 3 * 56] = ph0 + ph1 + ph2
    return bytes(blob), ro_vaddr, text_vaddr


def place_call(text, target, offset, kind, addend, destination):
    """Resolve a direct call or tail branch in one text image. Both
    coordinates are relative to the beginning of that image.
    """
    if not (0 <= offset <= len(text)-4 and 0 <= destination < len(text)):
        raise ValueError('call site or destination outside text')
    if target == 'x86-64' and kind in (ode_audit.R_X86_64_PLT32, ode_audit.R_X86_64_PC32):
        if not offset or text[offset-1] not in (0xe8, 0xe9) or addend != -4:
            raise ValueError('expected a direct x86-64 call or jump to a function entry')
        delta = destination - (offset + 4)
        if not -(1 << 31) <= delta < (1 << 31):
            raise ValueError('x86-64 call or jump out of range')
        struct.pack_into('<i', text, offset, delta)
        return
    opcodes = {ode_audit.R_AARCH64_CALL26: 0x94000000, ode_audit.R_AARCH64_JUMP26: 0x14000000}
    if target != 'arm64' or kind not in opcodes:
        raise ValueError(f'expected a call relocation for {target}, got {kind}')
    delta = destination - offset
    if offset % 4 or delta % 4 or not -(1 << 27) <= delta < (1 << 27):
        raise ValueError('AArch64 call or jump out of range or misaligned')
    word, = struct.unpack_from('<I', text, offset)
    if word != opcodes[kind] or addend != 0:
        raise ValueError('expected a direct AArch64 call or jump to a function entry')
    struct.pack_into('<I', text, offset, word | ((delta >> 2) & 0x03ffffff))


def link_executable(
    lib_objs,
    start_obj_bytes,
    carol_ocl_bytes,
    target,
    *,
    entry_rows,
    out_path=None,
    verifier="both",
    verify_bin=None,
    verify2_script=None,
):
    """Place the checked snapshots; re-audit before writing anything runnable."""
    if target == "x86-64":
        machine = ode_audit.EM_X86_64
        nop_unit = b"\x90"
    elif target == "arm64":
        machine = ode_audit.EM_AARCH64
        nop_unit = ode_audit._ARM64_NOP
    else:
        raise ValueError(f"unsupported target `{target}`")

    carol_ocl_text = carol_ocl_bytes.decode("utf-8")
    merged_text = bytearray()
    merged_rodata = bytearray()
    defined_funcs = {}
    topo_order = []
    reloc_recs = []
    pure_spec_chunks = []
    pure_proof_chunks = []
    contracts = {}

    for idx, (alias, o_bytes) in enumerate(lib_objs):
        elf = ode_audit.parse_elf64(o_bytes)
        if elf["target"] != target:
            raise ValueError(f"library `{alias}` target `{elf['target']}` != `{target}`")
        ocl_secs = elf["by_name"].get(ode_audit.CONTRACT_SECTION, [])
        if len(ocl_secs) != 1:
            raise ValueError(f"library `{alias}` must carry exactly one `{ode_audit.CONTRACT_SECTION}` section")
        lib_ocl_text = ocl_secs[0]["body"].decode("utf-8")
        contracts[alias] = lib_ocl_text
        raw_pf = ode_audit.embedded_proof(elf)
        p_order, helper_spec, raw_proof = ode_audit.split_proof_bundle(raw_pf)

        combined_lib_ocl = (helper_spec + "\n\n" if helper_spec.strip() else "") + lib_ocl_text
        def_map, priv_defs = match_spec_fns_to_carol(combined_lib_ocl, carol_ocl_text, f"lib{idx}")
        tsec = elf["by_name"][".text"][0]
        t_idx = tsec["idx"]

        glob_syms = [s for s in elf["symbols"] if s["shndx"] == t_idx and s["bind"] == ode_audit.STB_GLOBAL and s["name"]]
        if len(glob_syms) != 1:
            raise ValueError(f"library `{alias}` must have exactly 1 global `.text` symbol, got {len(glob_syms)}")
        exp_sym = glob_syms[0]["name"]
        if alias != exp_sym or alias != ode_canon.accord_symbol(ode_canon.blake3_b32(ocl_secs[0]["body"])):
            raise ValueError("call bindings must be contract symbols")
        loc_syms = [s for s in elf["symbols"] if s["shndx"] == t_idx and s["bind"] == ode_audit.STB_LOCAL and s["name"] and s["type"] in (0, ode_audit.STT_FUNC)]

        sym_map = {exp_sym: alias}
        for ls in loc_syms:
            sym_map[ls["name"]] = f"lib{idx}_{ls['name']}"

        pad_len = (-len(merged_text)) % 16
        if pad_len:
            merged_text += nop_unit * (pad_len // len(nop_unit))
        text_base = len(merged_text)
        merged_text += tsec["body"]

        ro_secs = elf["by_name"].get(".rodata", [])
        ro_idx = -1
        ro_base = 0
        if ro_secs:
            rsec = ro_secs[0]
            ro_idx = rsec["idx"]
            ro_pad = (-len(merged_rodata)) % 64
            if ro_pad:
                merged_rodata += bytes(ro_pad)
            ro_base = len(merged_rodata)
            merged_rodata += rsec["body"]

        syms = elf["symbols"]
        for sym in syms:
            if sym["shndx"] == t_idx and sym["name"] in sym_map:
                new_nm = sym_map[sym["name"]]
                if new_nm in defined_funcs:
                    raise ValueError(f"duplicate linked symbol `{new_nm}`")
                defined_funcs[new_nm] = (text_base + sym["value"], sym["size"], False)

        for s in elf["sections"]:
            if s["type"] == ode_audit.SHT_RELA and s["info"] == t_idx:
                for pos in range(0, len(s["body"]), 24):
                    r_off, r_info, r_addend = struct.unpack_from("<QQq", s["body"], pos)
                    r_type = r_info & 0xFFFFFFFF
                    rsym = syms[r_info >> 32]
                    if r_type == ode_audit.R_X86_64_PC32 and ro_idx >= 0 and rsym["shndx"] == ro_idx:
                        reloc_recs.append(("rodata", text_base + r_off, r_type, ro_base + rsym["value"] + r_addend))
                    elif (r_type in (ode_audit.R_X86_64_PLT32, ode_audit.R_AARCH64_CALL26, ode_audit.R_AARCH64_JUMP26)
                          or (r_type == ode_audit.R_X86_64_PC32 and rsym["shndx"] == 0)):
                        tgt = sym_map.get(rsym["name"])
                        if not tgt:
                            raise ValueError(f"library `{alias}` calls external symbol `{rsym['name']}`")
                        reloc_recs.append(("call", text_base + r_off, r_type, tgt, r_addend))
                    else:
                        raise ValueError(f"relocation type {r_type} not handled in library `{alias}`")

        lib_order = p_order if p_order is not None else [exp_sym]
        for fn in lib_order:
            topo_order.append(sym_map[fn])
        lib_blocks, full_def_map = _build_lib_ode2_chunks(
            lib_ocl_text, helper_spec, exp_sym, sym_map, def_map, priv_defs, idx
        )
        pure_spec_chunks.extend(lib_blocks)
        pure_proof_chunks.append(_rewrite_proof_sections(raw_proof.decode("utf-8"), sym_map, full_def_map))

    s_elf = ode_audit.parse_elf64(start_obj_bytes)
    start_proof_text = ode_audit.embedded_proof(s_elf).decode("utf-8")
    embedded = s_elf["by_name"].get(ode_audit.CONTRACT_SECTION, [])
    if len(embedded) != 1 or embedded[0]["body"] != carol_ocl_bytes:
        raise ValueError("runner and executable contracts differ")
    if s_elf["target"] != target:
        raise ValueError(f"`_start` target `{s_elf['target']}` != `{target}`")
    stsec = s_elf["by_name"][".text"][0]
    st_idx = stsec["idx"]
    pad_len = (-len(merged_text)) % 16
    if pad_len:
        merged_text += nop_unit * (pad_len // len(nop_unit))
    start_text_base = len(merged_text)
    merged_text += stsec["body"]

    s_syms = s_elf["symbols"]
    start_syms = [s for s in s_syms if s["shndx"] == st_idx and s["name"] == "_start"]
    if len(start_syms) != 1:
        raise ValueError("`_start` object must define exactly one `_start` symbol in `.text`")
    start_sym = start_syms[0]
    start_off = start_text_base + start_sym["value"]
    start_sz = start_sym["size"] if start_sym["size"] else len(stsec["body"]) - start_sym["value"]
    defined_funcs["_start"] = (start_off, start_sz, True)
    topo_order.append("_start")

    for s in s_elf["sections"]:
        if s["type"] == ode_audit.SHT_RELA and s["info"] == st_idx:
            for pos in range(0, len(s["body"]), 24):
                r_off, r_info, r_addend = struct.unpack_from("<QQq", s["body"], pos)
                r_type = r_info & 0xFFFFFFFF
                rsym = s_syms[r_info >> 32]
                tgt = rsym["name"]
                if tgt not in defined_funcs:
                    raise ValueError(f"`_start` calls missing library symbol `{tgt}`")
                reloc_recs.append(("call", start_text_base + r_off, r_type, tgt, r_addend))

    hdr_and_phdrs = 64 + 3 * 56
    ro_file_off = _up(hdr_and_phdrs, 64)
    ro_vaddr = LOAD_BASE + ro_file_off
    ro_seg_size = _up(max(ro_file_off + len(merged_rodata), PAGE), PAGE)
    text_vaddr = LOAD_BASE + ro_seg_size

    for rec in reloc_recs:
        if rec[0] == "rodata":
            _, r_off, r_type, ro_disp = rec
            disp = (ro_vaddr + ro_disp) - (text_vaddr + r_off)
            struct.pack_into("<i", merged_text, r_off, disp)
        else:
            _, r_off, r_type, tgt_nm, r_add = rec
            place_call(merged_text, target, r_off, r_type, r_add, defined_funcs[tgt_nm][0])

    helper_spec_bundle = "\n\n".join(pure_spec_chunks).strip()
    # Private declarations may extend the vocabulary, not edit an import.
    defs, _ = _extract_carol_defs_ode2(carol_ocl_text)
    bound = defs + "\n\n" + helper_spec_bundle
    for symbol, text in contracts.items():
        if ode_canon.canonicalize(bound, symbol)['canonical'] != text:
            raise ValueError(f"contract changed at link: {symbol}")
    all_raw_proof = "\n".join(c.strip() for c in pure_proof_chunks if c.strip())
    if all_raw_proof:
        all_raw_proof += "\n"
    all_raw_proof += start_proof_text
    proof_bundle = ode_audit.format_proof_bundle(topo_order, helper_spec_bundle, all_raw_proof).encode("utf-8")

    sym_entries = [
        {"name": nm, "vaddr": text_vaddr + off, "size": sz, "global": is_g}
        for nm, (off, sz, is_g) in defined_funcs.items()
    ]
    entry_vaddr = text_vaddr + start_off
    exec_bytes, _, _ = _emit_static_elf64(
        machine, bytes(merged_text), bytes(merged_rodata), sym_entries,
        entry_vaddr, carol_ocl_bytes, proof_bundle,
    )

    with tempfile.TemporaryDirectory(prefix="ode_link_exec_") as tmp:
        cand = os.path.join(tmp, "exec.bin")
        with open(cand, "wb") as f:
            f.write(exec_bytes)
        exp_ocl = os.path.join(tmp, "carol.acc")
        with open(exp_ocl, "wb") as f:
            f.write(carol_ocl_bytes)
        ares = audit_executable(
            cand, expect_ocl_path=exp_ocl, verifier=verifier, expected_entry=entry_rows,
            verify_bin=verify_bin, verify2_script=verify2_script,
        )
        if ares["verdict"] != "shown":
            raise ValueError("linked static executable failed audit:\n" + "\n".join(ares["errors"]))

    if out_path is not None:
        parent = os.path.dirname(os.path.abspath(out_path))
        os.makedirs(parent, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=parent) as dest:
            path = os.path.join(dest, "program")
            with open(path, "wb") as f:
                f.write(exec_bytes)
            os.chmod(path, 0o755)
            os.replace(path, out_path)
        ares["binary"] = os.path.abspath(out_path)
    return exec_bytes, ares


# ---------------------------------------------------------------------------
# Strict Static Linux ELF64 Executable Auditor (Table 3 + Grade A `--exec`)
# ---------------------------------------------------------------------------

def replay_entry(tmp, target, expected, embedded, rows, proof, verifier, *,
                 imports=(), verify_bin=None, verify2_script=None):
    """Both readers get the same snapshot. Only an explicit list of
    declarations selects conditional verification. The success messages
    for this and a complete executable are intentionally disjoint.
    """
    if verifier not in ode_audit.VALID_VERIFIERS:
        raise ValueError(f"unknown verifier {verifier!r}")
    stmt = os.path.join(tmp, "exec.statement")
    statement.write_records(stmt, rows)
    paths = []
    for name, data in (("expected.acc", expected), ("embedded.acc", embedded), ("records", proof)):
        path = os.path.join(tmp, name)
        with open(path, "wb") as f:
            f.write(data)
        paths.append(path)
    args = ["--runner" if imports else "--exec", statement.TABLES[target], *paths[:2], stmt, paths[2], *imports]
    cmds = {}
    if verifier in ("odeverify", "both"):
        cmds["odeverify"] = [ode_audit._find_odeverify(verify_bin)]
    if verifier in ("verify2", "both"):
        cmds["verify2"] = ode_audit._find_verify2(verify2_script)
    results = {}
    for name, cmd in cmds.items():
        proc = subprocess.run(cmd + args, capture_output=True, text=True)
        out = (proc.stdout + proc.stderr).strip()
        accepted = out == "requires " + " ".join(imports) if imports else out.startswith("shown")
        results[name] = dict(ok=proc.returncode == 0 and accepted, returncode=proc.returncode, output=out)
    return results


def entry_lines(target, rows):
    yield "fn _start"
    if target == "arm64":
        yield "machine arm64"
    for a, b, ins, need in rows:
        nf = f" needs={need}" if need else ""
        yield f"i {a} {b}{nf} {ins}"


def audit_executable(
    bin_path,
    expect_ocl_path=None,
    expect_contract_id=None,
    verifier="both",
    verify_bin=None,
    verify2_script=None,
    review_contract=False,
    expected_entry=None,
):
    """Audit a standalone static Linux ELF64 executable against Carol's raw canonical `.acc` contract."""
    errors = []
    if expect_contract_id is not None or expect_ocl_path is not None:
        audit_mode = "match_expected"
    elif review_contract:
        audit_mode = "review_embedded"
    else:
        audit_mode = "validate_embedded"
    res = {
        "verdict": "refused",
        "kind": "executable",
        "audit_mode": audit_mode,
        "binary": os.path.abspath(bin_path),
        "binary_hash": None,
        "binary_b32": None,
        "contract_id": None,
        "contract_b32": None,
        "contract_source": None,
        "canonical_ocl": None,
        "symbol": "_start",
        "target": None,
        "abi": None,
        "entry": None,
        "front_end": "ELF64 ET_EXEC + decoder (Python); direct raw `.acc` in verifier",
        "coverage": {},
        "verifiers": {},
        "verifier_output": "",
        "errors": errors,
    }
    if not os.path.isfile(bin_path):
        errors.append(f"binary not found: {bin_path}")
        return res
    with open(bin_path, "rb") as f:
        bin_bytes = f.read()
    bh = ode_canon.blake3_b32(bin_bytes)
    res["binary_hash"] = bh
    res["binary_b32"] = bh

    try:
        elf = parse_elf64_exec(bin_bytes)
    except ValueError as exc:
        errors.append(str(exc))
        return res
    target = elf["target"]
    res["target"] = target
    res["abi"] = "Linux ELF64 AArch64 static syscalls" if target == "arm64" else "Linux ELF64 x86-64 static syscalls"
    res["entry"] = elf["entry"]

    # 1. Program headers: ONLY PT_LOAD and PT_GNU_STACK; strict W^X; zero PF_W PT_LOAD; non-exec stack.
    load_segs = []
    gnu_stacks = []
    for ph in elf["phdrs"]:
        pt = ph["type"]
        if pt == PT_LOAD:
            load_segs.append(ph)
        elif pt == PT_GNU_STACK:
            gnu_stacks.append(ph)
        else:
            errors.append(f"forbidden ELF program header type {pt:#x} (only PT_LOAD and PT_GNU_STACK allowed)")
    if len(gnu_stacks) != 1:
        errors.append(f"expected exactly 1 PT_GNU_STACK program header, got {len(gnu_stacks)}")
    elif gnu_stacks[0]["flags"] & PF_X:
        errors.append("PT_GNU_STACK marks stack executable (PF_X set)")

    page_spans = []
    exec_segs = []
    ro_segs = []
    for seg in load_segs:
        if (seg["vaddr"] - seg["offset"]) % PAGE != 0:
            errors.append(f"PT_LOAD[{seg['idx']}] is not page-aligned: vaddr={seg['vaddr']:#x}, off={seg['offset']:#x}")
        if seg["filesz"] != seg["memsz"]:
            errors.append(f"PT_LOAD[{seg['idx']}] filesz ({seg['filesz']}) != memsz ({seg['memsz']})")
        if seg["flags"] & PF_W:
            errors.append(f"PT_LOAD[{seg['idx']}] is writable (PF_W forbidden in static verified executable)")
        lo = (seg["vaddr"] // PAGE) * PAGE
        hi = _up(seg["vaddr"] + seg["memsz"], PAGE)
        page_spans.append((lo, hi, seg["idx"]))
        if seg["flags"] & PF_X:
            if seg["flags"] != (PF_R | PF_X):
                errors.append(f"executable PT_LOAD[{seg['idx']}] flags must be PF_R|PF_X, got {seg['flags']:#x}")
            exec_segs.append(seg)
        else:
            if seg["flags"] != PF_R:
                errors.append(f"read-only PT_LOAD[{seg['idx']}] flags must be PF_R, got {seg['flags']:#x}")
            ro_segs.append(seg)
    for i in range(len(page_spans)):
        for j in range(i + 1, len(page_spans)):
            if page_spans[i][0] < page_spans[j][1] and page_spans[j][0] < page_spans[i][1]:
                errors.append(f"PT_LOAD[{page_spans[i][2]}] and PT_LOAD[{page_spans[j][2]}] overlap on a page")
    if len(exec_segs) != 1:
        errors.append(f"expected exactly 1 executable PT_LOAD segment, got {len(exec_segs)}")
    if len(ro_segs) > 1:
        errors.append(f"expected at most 1 read-only PT_LOAD segment, got {len(ro_segs)}")
    if errors:
        return res

    exec_seg = exec_segs[0]

    # 2. Sections: forbid startup hooks, extra SHF_EXECINSTR sections, any SHT_REL/SHT_RELA on core sections.
    text_secs = elf["by_name"].get(".text", [])
    if len(text_secs) != 1 or text_secs[0]["size"] == 0:
        errors.append("executable must contain exactly one non-empty `.text` section")
        return res
    tsec = text_secs[0]
    t_idx = tsec["idx"]
    if (tsec["addr"] != exec_seg["vaddr"] or tsec["offset"] != exec_seg["offset"]
            or tsec["size"] != exec_seg["filesz"]):
        errors.append("executable PT_LOAD segment does not match `.text` byte for byte")
        return res

    ro_secs = elf["by_name"].get(".rodata", [])
    if len(ro_secs) > 1:
        errors.append(f"multiple `.rodata` sections ({len(ro_secs)}) are forbidden")
        return res
    if ro_secs:
        rsec = ro_secs[0]
        if not ro_segs:
            errors.append("`.rodata` present with no PF_R PT_LOAD segment")
            return res
        rs = ro_segs[0]
        if not (rs["vaddr"] <= rsec["addr"] and rsec["addr"] + rsec["size"] <= rs["vaddr"] + rs["filesz"]):
            errors.append("`.rodata` extends outside PF_R PT_LOAD segment")
            return res

    protected_idxs = {t_idx}
    if ro_secs:
        protected_idxs.add(ro_secs[0]["idx"])
    for sec_nm in (ode_audit.CONTRACT_SECTION, ode_audit.PROOF_SECTION):
        for sc in elf["by_name"].get(sec_nm, []):
            protected_idxs.add(sc["idx"])

    for s in elf["sections"][1:]:
        nm = s["name"]
        if (s["type"] in FORBIDDEN_HOOK_TYPES
                or nm in FORBIDDEN_HOOK_NAMES
                or any(nm.startswith(p) for p in FORBIDDEN_HOOK_PREFIXES)):
            errors.append(f"forbidden startup/teardown hook section `{nm}` (type={s['type']})")
        if (s["flags"] & ode_audit.SHF_EXECINSTR) and s["idx"] != t_idx:
            errors.append(f"extra executable section `{nm}` outside `.text`")
        if s["type"] in (ode_audit.SHT_REL, ode_audit.SHT_RELA) and s["info"] in protected_idxs:
            errors.append(f"relocation section `{nm}` targeting protected section in static executable")
    if errors:
        return res

    # 3. Embedded `.accord` and `.accord.proof` (mandatory, non-allocated, exact byte match with Carol).
    ocl_secs = elf["by_name"].get(ode_audit.CONTRACT_SECTION, [])
    if len(ocl_secs) != 1 or ocl_secs[0]["flags"] != 0 or not ocl_secs[0]["body"]:
        errors.append(f"executable must embed exactly one non-allocated `{ode_audit.CONTRACT_SECTION}` section")
        return res
    emb_ocl_bytes = ocl_secs[0]["body"]
    cid = ode_canon.blake3_b32(emb_ocl_bytes)
    res["contract_id"] = cid
    res["contract_b32"] = cid
    res["canonical_ocl"] = emb_ocl_bytes.decode("utf-8", errors="replace")
    res["obligations"] = _extract_exec_obligations(res["canonical_ocl"])
    res["contract_source"] = (
        f"embedded {ode_audit.CONTRACT_SECTION} (exact byte match with --contract)" if expect_ocl_path is not None
        else f"embedded {ode_audit.CONTRACT_SECTION}"
    )
    if expect_contract_id is not None and cid != expect_contract_id:
        errors.append(f"contract ID mismatch: embedded `{cid}` != expected `{expect_contract_id}`")
        return res
    if expect_ocl_path is not None:
        if not os.path.isfile(expect_ocl_path):
            errors.append(f"contract file not found: {expect_ocl_path}")
            return res
        with open(expect_ocl_path, "rb") as f:
            exp_ocl_bytes = f.read()
        if exp_ocl_bytes != emb_ocl_bytes:
            errors.append(f"embedded `{ode_audit.CONTRACT_SECTION}` bytes do not match Carol's chosen contract")
            return res
    else:
        exp_ocl_bytes = emb_ocl_bytes

    try:
        raw_bundle = ode_audit.embedded_proof(elf)
        res["proof_bytes"] = len(raw_bundle)
        p_order, helper_spec, raw_proof = ode_audit.split_proof_bundle(raw_bundle)
    except ValueError as exc:
        errors.append(str(exc))
        return res
    if not p_order or p_order[-1] != "_start":
        errors.append(f"proof bundle order must end with `_start`, got {p_order}")
        return res
    pure_order = p_order[:-1]

    # 4. Symbols: zero SHN_UNDEF, e_entry == st_value(_start), every `.text` symbol accounted for.
    text_syms = {}
    for sym in elf["symbols"][1:]:
        if sym["shndx"] == 0:
            errors.append(f"external symbol `{sym['name']}` (SHN_UNDEF) forbidden in static executable")
            continue
        if sym["shndx"] == t_idx and sym["name"] and sym["type"] in (0, ode_audit.STT_FUNC):
            if sym["name"] in text_syms:
                errors.append(f"duplicate `.text` symbol `{sym['name']}`")
            text_syms[sym["name"]] = sym
    if "_start" not in text_syms:
        errors.append("executable lacks `_start` symbol in `.text`")
        return res
    if elf["entry"] != text_syms["_start"]["value"]:
        errors.append(f"ELF e_entry ({elf['entry']:#x}) != `_start` address ({text_syms['_start']['value']:#x})")
        return res
    if set(p_order) != set(text_syms.keys()):
        errors.append(f"proof function set {sorted(p_order)} != `.text` symbols {sorted(text_syms)}")
        return res
    if errors:
        return res

    # 5. Decode 100% of `.text` (all pure callees + `_start`) and check strict NOP-only padding.
    text_bytes = tsec["body"]
    text_vaddr = tsec["addr"]
    with tempfile.TemporaryDirectory(prefix="ode_exec_audit_") as tmp:
        snap = os.path.join(tmp, "exec.bin")
        with open(snap, "wb") as f:
            f.write(bin_bytes)

        spans = []
        start_rows = None
        for fn_sym in p_order:
            try:
                if target == "arm64":
                    rows_n = arm64_obj.read_with_needs(snap, fn_sym)
                elif fn_sym == "_start":
                    rows_n, _ = kdecode.read_exec_entry_with_needs(snap, fn_sym, 0, 0)
                else:
                    rows_n, _ = kdecode.read_with_needs(snap, fn_sym, 0, 0)
            except BaseException as exc:
                errors.append(f"instruction decode failed for `{fn_sym}`: {exc}")
                return res
            if not rows_n or rows_n[0][0] != 0:
                errors.append(f"bad decoded instructions for `{fn_sym}`")
                return res
            for k in range(len(rows_n) - 1):
                if rows_n[k][1] != rows_n[k + 1][0]:
                    errors.append(f"gap in decoded `.text` of `{fn_sym}`")
                    return res
            rel_start = text_syms[fn_sym]["value"] - text_vaddr
            span_len = rows_n[-1][1]
            rel_end = rel_start + span_len
            if rel_start < 0 or rel_end > len(text_bytes):
                errors.append(f"decoded span of `{fn_sym}` outside `.text`")
                return res
            if text_syms[fn_sym]["size"] and text_syms[fn_sym]["size"] < span_len:
                errors.append(f"symbol `{fn_sym}` size smaller than decoded span")
                return res
            spans.append((rel_start, rel_end, fn_sym, rows_n))
            if fn_sym == "_start":
                start_rows = rows_n

        spans.sort(key=lambda item: (item[0], -item[1]))
        if spans[0][0] != 0:
            errors.append(f"leading bytes before first function `{spans[0][2]}` in `.text`")
            return res
        covered_end = 0
        insn_count = 0
        for rel_start, rel_end, fn_sym, rows_n in spans:
            if rel_start < covered_end:
                errors.append(f"overlapping `.text` span at `{fn_sym}`")
                return res
            gap = text_bytes[covered_end:rel_start]
            if not ode_audit._is_pure_nop_pad(gap, target):
                errors.append(f"non-NOP padding before `{fn_sym}` ({gap[:16].hex()})")
                return res
            covered_end = rel_end
            insn_count += len(rows_n)
        tail = text_bytes[covered_end:]
        if not ode_audit._is_pure_nop_pad(tail, target):
            errors.append(f"trailing non-NOP bytes in `.text` ({tail[:16].hex()})")
            return res

        res["coverage"] = {
            "functions": len(p_order),
            "local_helpers": len(pure_order),
            "pure_callees": len(pure_order),
            "instructions": insn_count,
            "code_bytes": covered_end,
            "text_bytes": len(text_bytes),
            "exported_symbols": 1,
            "extra_exec_sections": 0,
            "hooks": 0,
            "undef_symbols": 0,
        }

        # 6. Build STATEMENT (pure callees + `_start` decoded instructions only; zero `_start` contract lines,
        # and zero `def` lines colliding with Carol's `.acc` definitions).
        if pure_order:
            carol_defs_txt, carol_def_names = _extract_carol_defs_ode2(exp_ocl_bytes.decode("utf-8"))
            full_pure_spec = (carol_defs_txt + "\n\n" if carol_defs_txt.strip() else "") + helper_spec
            raw_stmt_lines = statement.statement(full_pure_spec, [(snap, s) for s in pure_order])
            stmt_lines = [
                ln for ln in raw_stmt_lines
                if not (ln.startswith("def ") and len(ln.split()) >= 2 and ln.split()[1] in carol_def_names)
            ]
        else:
            stmt_lines = []
        if expected_entry is not None and expected_entry != start_rows:
            errors.append("linked _start differs from the runner's decoded instructions or calls")
            return res
        stmt_lines.extend(entry_lines(target, start_rows))
        try:
            verifiers_out = replay_entry(tmp, target, exp_ocl_bytes, emb_ocl_bytes, stmt_lines, raw_proof,
                                         verifier, verify_bin=verify_bin, verify2_script=verify2_script)
        except (ValueError, FileNotFoundError) as exc:
            errors.append(str(exc))
            return res
        for name, result in verifiers_out.items():
            if not result["ok"]:
                errors.append(f"{name} refused (rc={result['returncode']}): {result['output']}")
        res["verifiers"] = verifiers_out
        res["verifier_output"] = " | ".join(f"{k}: {v['output']}" for k, v in verifiers_out.items())
        if errors:
            return res

    res["verdict"] = "shown"
    return res
