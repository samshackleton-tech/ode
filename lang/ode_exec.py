"""Static Linux ELF64 executable linker, `_start` prover, and strict `ET_EXEC` auditor.

Implements `paper/PROPOSALS/proof-carrying-executables.md`:
  - Pure-Python static ELF64 linker (`link_executable`) producing strict W^X zero-libc Linux
    executables (`PT_LOAD[0]` PF_R at `0x400000`, `PT_LOAD[1]` PF_R|PF_X `.text` at `0x401000`,
    `PT_GNU_STACK` PF_R|PF_W, embedded `.ode.ocl` and `.ode.proof`), reusing embedded proofs
    from proof-carrying library `.o` files without re-proving library code.
  - Strict static `ET_EXEC` container auditor (`audit_executable`) enforcing all Table 3 invariants
    and invoking Lean `odeverify --exec` and/or Rust `ode-verify2 --exec` directly on Carol's raw
    canonical `.ocl` bytes.
  - Deterministic symbolic prover (`prove_start_elf`) emitting `for _start` proof certificates
    using `kcheck/kprove.py` Farkas/Gomory derivations.
"""

import math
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
import ode_audit
import ode_canon
import ode2_parse
import statement
import kdecode
import klin
import kprove
import varith
import obj as arm64_obj
import table as isa_table

ET_EXEC = 2
PT_LOAD = 1
PT_DYNAMIC = 2
PT_INTERP = 3
PT_TLS = 7
PT_GNU_STACK = 0x6474E551

PF_X = 0x1
PF_W = 0x2
PF_R = 0x4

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


def _parse_ocl_spec_fns(ocl_text):
    """Extract `{name: (params, ret_ty, header_clauses, body)}` from Ode 2.0 `.ocl` text."""
    out = {}
    lines = ocl_text.splitlines()
    i = 0
    while i < len(lines):
        m = re.match(r"^\s*spec\s+fn\s+([A-Za-z_]\w*)\s*\(([^)]*)\)\s*->\s*([^{]+?)\s*(\{.*)?$", lines[i])
        if not m:
            i += 1
            continue
        name = m.group(1)
        params_raw = m.group(2).strip()
        ret_ty = m.group(3).strip()
        brace_tail = m.group(4)
        params = []
        if params_raw:
            for part in params_raw.split(","):
                pn, _, pt = part.partition(":")
                params.append((pn.strip(), pt.strip()))
        i += 1
        clauses = []
        body_lines = []
        depth = 0
        if brace_tail is not None:
            depth = brace_tail.count("{") - brace_tail.count("}")
            body_lines.append(brace_tail)
        else:
            while i < len(lines) and "{" not in lines[i]:
                s = lines[i].strip()
                if s:
                    clauses.append(s)
                i += 1
        while i < len(lines) and (depth > 0 or not body_lines):
            ln = lines[i]
            depth += ln.count("{") - ln.count("}")
            body_lines.append(ln)
            i += 1
            if depth == 0:
                break
        out[name] = (params, ret_ty, clauses, "\n".join(body_lines))
    return out


def _canon_fn_shape(name, fns_map, memo):
    """Canonical alpha-invariant structural fingerprint of `spec fn name`."""
    if name in memo:
        return memo[name]
    params, ret_ty, clauses, body = fns_map[name]
    memo[name] = ("@SELF", tuple(pt for _, pt in params), ret_ty)
    param_map = {pn: f"@P{idx}" for idx, (pn, _) in enumerate(params)}
    toks = re.findall(
        r"[A-Za-z_]\w*|0[xX][0-9a-fA-F]+|\d+|>>>|\+%|-\%|\*%|\.\.|==|!=|<=|>=|->|\S",
        "\n".join(clauses) + "\n" + body,
    )
    # Pre-find comprehension binders `[ ... for VAR in ... ]` keyed by `[` token index.
    comp_binder = {}
    for k, tk in enumerate(toks):
        if tk == "[":
            bdepth = 0
            for m in range(k + 1, len(toks)):
                if toks[m] == "[":
                    bdepth += 1
                elif toks[m] == "]":
                    if bdepth == 0:
                        break
                    bdepth -= 1
                elif bdepth == 0 and toks[m] == "for" and m + 2 < len(toks) and toks[m + 2] == "in":
                    comp_binder[k] = toks[m + 1]
                    break
    local_map = {}
    comp_stack = []
    out_toks = []
    j = 0
    while j < len(toks):
        t = toks[j]
        if t == ";":
            j += 1
            continue
        if t == "," and j + 1 < len(toks) and toks[j + 1] == "]":
            j += 1
            continue
        if t == "[":
            if j in comp_binder:
                vn = comp_binder[j]
                prev = local_map.get(vn)
                local_map[vn] = f"@C{len(comp_stack)}"
                comp_stack.append((vn, prev))
            else:
                comp_stack.append(None)
            out_toks.append(t)
            j += 1
            continue
        if t == "]":
            if comp_stack:
                ent = comp_stack.pop()
                if ent is not None:
                    vn, prev = ent
                    if prev is None:
                        local_map.pop(vn, None)
                    else:
                        local_map[vn] = prev
            out_toks.append(t)
            j += 1
            continue
        if t == "let" and j + 1 < len(toks) and re.fullmatch(r"[A-Za-z_]\w*", toks[j + 1]):
            vn = toks[j + 1]
            if vn not in local_map:
                local_map[vn] = f"@L{len(local_map)}"
            out_toks.extend([t, local_map[vn]])
            j += 2
            continue
        if t == "for" and j + 1 < len(toks) and toks[j + 1] in local_map:
            out_toks.extend([t, local_map[toks[j + 1]]])
            j += 2
            continue
        if t in local_map:
            out_toks.append(local_map[t])
        elif t in param_map:
            out_toks.append(param_map[t])
        elif t == name and j + 1 < len(toks) and toks[j + 1] == "(":
            out_toks.append("@SELF")
        elif t in fns_map and j + 1 < len(toks) and toks[j + 1] == "(":
            out_toks.append(("CALL", _canon_fn_shape(t, fns_map, memo)))
        elif re.fullmatch(r"0[xX][0-9a-fA-F]+|\d+", t):
            out_toks.append(str(int(t, 0)))
        else:
            out_toks.append(t)
        j += 1
    sig = (tuple(pt for _, pt in params), ret_ty, tuple(out_toks))
    memo[name] = sig
    return sig


def match_spec_fns_to_carol(lib_ocl_text, carol_ocl_text, private_prefix):
    """Map every `spec fn` in `lib_ocl_text` to Carol's structurally matching `spec fn` name,
    or to `f"{private_prefix}_{nm}"` for private library helper definitions."""
    lib_fns = _parse_ocl_spec_fns(lib_ocl_text)
    carol_fns = _parse_ocl_spec_fns(carol_ocl_text)
    carol_memo = {}
    carol_by_sig = {}
    for cnm in carol_fns:
        carol_by_sig[_canon_fn_shape(cnm, carol_fns, carol_memo)] = cnm
    lib_memo = {}
    rename = {}
    private_defs = []
    for lnm in lib_fns:
        sig = _canon_fn_shape(lnm, lib_fns, lib_memo)
        if sig in carol_by_sig:
            rename[lnm] = carol_by_sig[sig]
        else:
            rename[lnm] = f"{private_prefix}_{lnm}"
            private_defs.append(lnm)
    return rename, private_defs


def _rename_idents(text, mapping):
    if not mapping:
        return text
    pat = re.compile(r"\b(" + "|".join(re.escape(k) for k in sorted(mapping, key=len, reverse=True)) + r")\b")
    return pat.sub(lambda m: mapping[m.group(1)], text)


def _rename_sexpr_calls(text, mapping):
    if not mapping:
        return text
    pat = re.compile(r"\(call\s+(" + "|".join(re.escape(k) for k in sorted(mapping, key=len, reverse=True)) + r")(?=\s|\))")
    return pat.sub(lambda m: "(call " + mapping[m.group(1)], text)


def _rewrite_proof_sections(raw_proof_text, sym_map, def_map):
    out_lines = []
    for line in raw_proof_text.splitlines():
        s = line.strip()
        if s.startswith("for "):
            fn = s[4:].strip()
            out_lines.append("for " + sym_map.get(fn, fn))
        else:
            out_lines.append(_rename_sexpr_calls(line, def_map))
    return "\n".join(out_lines)


def parse_exec_contract_params(ocl_bytes):
    """Parse `(stack_bytes, max_stdin_or_none, ensures_rhs_text)` from Carol's `executable { ... }` `.ocl`."""
    text = ocl_bytes.decode("utf-8") if isinstance(ocl_bytes, bytes) else ocl_bytes
    m = re.search(r"(?ms)^\s*executable\s*\{(.*?)\}", text)
    if not m:
        raise ValueError("missing `executable { ... }` block in `.ocl` contract")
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
    """Return `(defs_ode2_text, set_of_def_names)` for all `spec fn` and `const` in Carol's `.ocl`."""
    head = re.split(r"(?m)^\s*executable\s*\{", carol_ocl_text, maxsplit=1)[0]
    ast = ode2_parse.parse_ode2(head, src="<carol.ocl>")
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

    all_names = [d[0] for d in sec_defs] + [".shstrtab", ".ode.ocl", ode_audit.PROOF_SECTION]
    shstr = bytearray(b"\x00")
    sh_name_off = {}
    for nm in all_names:
        sh_name_off[nm] = len(shstr)
        shstr.extend(nm.encode("utf-8") + b"\x00")

    shstr_off = append_sec(shstr, 1)
    sec_defs.append((".shstrtab", ode_audit.SHT_STRTAB, 0, 0, shstr_off, len(shstr), 0, 0, 1, 0))
    ocl_off = append_sec(ocl_bytes, 1)
    sec_defs.append((".ode.ocl", ode_audit.SHT_PROGBITS, 0, 0, ocl_off, len(ocl_bytes), 0, 0, 1, 0))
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


def link_executable(
    lib_objs,
    start_obj_bytes,
    start_proof_text,
    carol_ocl_bytes,
    target,
    out_path=None,
    verifier="both",
    verify_bin=None,
    verify2_script=None,
):
    """Link proof-carrying pure library `.o` files (`[(alias, o_bytes), ...]`) + Bob's `_start` `.o`
    into a standalone static Linux ELF64 executable, reusing library embedded proofs verbatim."""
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

    for idx, (alias, o_bytes) in enumerate(lib_objs):
        elf = ode_audit.parse_elf64(o_bytes)
        if elf["target"] != target:
            raise ValueError(f"library `{alias}` target `{elf['target']}` != `{target}`")
        ocl_secs = elf["by_name"].get(".ode.ocl", [])
        if len(ocl_secs) != 1:
            raise ValueError(f"library `{alias}` must carry exactly one `.ode.ocl` section")
        lib_ocl_text = ocl_secs[0]["body"].decode("utf-8")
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
            tgt_va = text_vaddr + defined_funcs[tgt_nm][0]
            if r_type in (ode_audit.R_X86_64_PLT32, ode_audit.R_X86_64_PC32):
                disp = (tgt_va + r_add) - (text_vaddr + r_off)
                struct.pack_into("<i", merged_text, r_off, disp)
            elif r_type in (ode_audit.R_AARCH64_CALL26, ode_audit.R_AARCH64_JUMP26):
                delta = (tgt_va + r_add) - (text_vaddr + r_off)
                if delta % 4 != 0 or not (-(1 << 27) <= delta < (1 << 27)):
                    raise ValueError(f"AArch64 call/jump target `{tgt_nm}` out of range ({delta})")
                imm26 = (delta >> 2) & 0x03FFFFFF
                old_w, = struct.unpack_from("<I", merged_text, r_off)
                struct.pack_into("<I", merged_text, r_off, (old_w & 0xFC000000) | imm26)
            else:
                raise ValueError(f"relocation type {r_type} not handled")

    helper_spec_bundle = "\n\n".join(pure_spec_chunks).strip()
    all_raw_proof = "\n".join(c.strip() for c in pure_proof_chunks if c.strip())
    if all_raw_proof:
        all_raw_proof += "\n"
    all_raw_proof += start_proof_text.strip() + "\n"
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
        exp_ocl = os.path.join(tmp, "carol.ocl")
        with open(exp_ocl, "wb") as f:
            f.write(carol_ocl_bytes)
        ares = audit_executable(
            cand, expect_ocl_path=exp_ocl, verifier=verifier,
            verify_bin=verify_bin, verify2_script=verify2_script,
        )
        if ares["verdict"] != "shown":
            raise RuntimeError("linked static executable failed audit:\n" + "\n".join(ares["errors"]))

    if out_path is not None:
        os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
        with open(out_path, "wb") as f:
            f.write(exec_bytes)
        os.chmod(out_path, 0o755)
    return exec_bytes, ares


# ---------------------------------------------------------------------------
# Strict Static Linux ELF64 Executable Auditor (Table 3 + Grade A `--exec`)
# ---------------------------------------------------------------------------

def audit_executable(
    bin_path,
    expect_ocl_path=None,
    expect_contract_id=None,
    verifier="both",
    verify_bin=None,
    verify2_script=None,
    review_contract=False,
):
    """Audit a standalone static Linux ELF64 executable against Carol's raw canonical `.ocl` contract."""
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
        "front_end": "ELF64 ET_EXEC + decoder (Python); direct raw `.ocl` in verifier",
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
    for sec_nm in (".ode.ocl", ode_audit.PROOF_SECTION):
        for sc in elf["by_name"].get(sec_nm, []):
            protected_idxs.add(sc["idx"])

    for s in elf["sections"][1:]:
        nm = s["name"]
        if (s["type"] in ode_audit.FORBIDDEN_HOOK_TYPES
                or nm in ode_audit.FORBIDDEN_HOOK_NAMES
                or any(nm.startswith(p) for p in ode_audit.FORBIDDEN_HOOK_PREFIXES)):
            errors.append(f"forbidden startup/teardown hook section `{nm}` (type={s['type']})")
        if (s["flags"] & ode_audit.SHF_EXECINSTR) and s["idx"] != t_idx:
            errors.append(f"extra executable section `{nm}` outside `.text`")
        if s["type"] in (ode_audit.SHT_REL, ode_audit.SHT_RELA) and s["info"] in protected_idxs:
            errors.append(f"relocation section `{nm}` targeting protected section in static executable")
    if errors:
        return res

    # 3. Embedded `.ode.ocl` and `.ode.proof` (mandatory, non-allocated, exact byte match with Carol).
    ocl_secs = elf["by_name"].get(".ode.ocl", [])
    if len(ocl_secs) != 1 or ocl_secs[0]["flags"] != 0 or not ocl_secs[0]["body"]:
        errors.append("executable must embed exactly one non-allocated `.ode.ocl` section")
        return res
    emb_ocl_bytes = ocl_secs[0]["body"]
    cid = ode_canon.blake3_b32(emb_ocl_bytes)
    res["contract_id"] = cid
    res["contract_b32"] = cid
    res["canonical_ocl"] = emb_ocl_bytes.decode("utf-8", errors="replace")
    res["obligations"] = _extract_exec_obligations(res["canonical_ocl"])
    res["contract_source"] = (
        "embedded .ode.ocl (exact byte match with --contract)" if expect_ocl_path is not None
        else "embedded .ode.ocl"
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
            errors.append("embedded `.ode.ocl` bytes do not match Carol's chosen contract")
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
        # and zero `def` lines colliding with Carol's `.ocl` definitions).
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
        stmt_lines.append("fn _start")
        if target == "arm64":
            stmt_lines.append("machine arm64")
        for a, b, ins, need in start_rows:
            nf = f" needs={need}" if need else ""
            stmt_lines.append(f"i {a} {b}{nf} {ins}")

        stmt_path = os.path.join(tmp, "exec.statement")
        statement.write_records(stmt_path, stmt_lines)
        proof_path = os.path.join(tmp, "exec.proof")
        with open(proof_path, "wb") as f:
            f.write(raw_proof)
        exp_ocl_file = os.path.join(tmp, "expected.ocl")
        emb_ocl_file = os.path.join(tmp, "embedded.ocl")
        with open(exp_ocl_file, "wb") as f:
            f.write(exp_ocl_bytes)
        with open(emb_ocl_file, "wb") as f:
            f.write(emb_ocl_bytes)

        table_path = statement.TABLES[target]
        run_lean = verifier in ("odeverify", "both")
        run_v2 = verifier in ("verify2", "both")
        cmds = []
        if run_lean:
            try:
                lean_bin = ode_audit._find_odeverify(verify_bin)
            except FileNotFoundError as exc:
                errors.append(str(exc))
                return res
            cmds.append(("odeverify", [lean_bin, "--exec", table_path, exp_ocl_file, emb_ocl_file, stmt_path, proof_path]))
        if run_v2:
            try:
                v2_cmd = ode_audit._find_verify2(verify2_script)
            except FileNotFoundError as exc:
                errors.append(str(exc))
                return res
            cmds.append(("verify2", v2_cmd + ["--exec", table_path, exp_ocl_file, emb_ocl_file, stmt_path, proof_path]))

        verifiers_out = {}
        for vname, cmd in cmds:
            proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            out_txt = (proc.stdout + proc.stderr).strip()
            ok = (proc.returncode == 0) and out_txt.startswith("shown")
            verifiers_out[vname] = {"ok": ok, "returncode": proc.returncode, "output": out_txt}
            if not ok:
                errors.append(f"{vname} refused (rc={proc.returncode}): {out_txt}")
        res["verifiers"] = verifiers_out
        res["verifier_output"] = " | ".join(f"{k}: {v['output']}" for k, v in verifiers_out.items())
        if errors:
            return res

    res["verdict"] = "shown"
    return res
