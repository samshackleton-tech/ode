#!/usr/bin/env python3
"""Carol's recipient receipt for `x86_decode.o` and standalone zero-libc `x86-decode-check`.

1. Audits both the `x86_decode_one` ELF64 object (`zbkq7szk...`) and the standalone static
   Linux ELF64 executable `x86-decode-check` (`r3vatnat...`) with both `odeverify` and
   `ode-verify2` against Carol's pinned Accord contracts.
2. Compiles all 15 Lean 4 modules for the live `core/x86.tab` soundness, completeness,
   prefix-free uniqueness, and executable-receipt theorems, checks that all 14 exported
   theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, and links the
   native `x86-decode-receipt` binary.
3. Runs `x86-decode-receipt` directly on the live `core/x86.tab` bytes, Carol's Accord
   contract bytes, embedded `.accord` bytes, decoded statements, and embedded `.accord.proof`
   certificates (zero compiler, zero prover, zero execution of submitted machine code).
4. With `--controls`, mutates `core/x86.tab` itself, all 24 `x86_decode_one` equations,
   all 44 exec equations, bounds, linear preconditions, return intervals, stack budgets,
   `needs(...)`, `.accord` bytes, library proofs, pure-callee proofs, and `_start` proofs
   (85 controls per ISA), requiring every control to be refused.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
PROOF_CORE = ROOT / "proof-core"
for d in (ROOT / "lang", PROOF_CORE, ROOT / "kcheck", ROOT / "arm64", ROOT / "core", ROOT / "advice"):
    s = str(d)
    if s not in sys.path:
        sys.path.insert(0, s)

import kdecode
import obj as arm64_obj
import ode_audit
import ode_exec
import statement

ONE_CID = "zbkq7szkudeuyyvr5u6jqn4w5medvmk6yphrhktji5w2326n6qsq"
ONE_SYM = "accord_" + ONE_CID
ONE_OCL = HERE / "orders" / f"{ONE_CID}.acc"
EXEC_CID = "r3vatnatb7yoesjzqmknxpsyzq32i5afhnhqeedi4s7yczy665fq"
CAROL_EXEC_OCL = HERE / "carol_x86_decode.acc"
X86_TAB = ROOT / "core" / "x86.tab"

LEAN_MODULES = (
    "DecodeEval",
    "X86TabData",
    "X86TabDec",
    "X86DecodeDefs",
    "X86TabCore",
    "X86DecodeBridge",
    "X86TabSound",
    "X86TabSound1",
    "X86TabSound2",
    "X86TabComplete",
    "X86TabCompleteVec",
    "X86TabCompleteLeg1",
    "X86TabCompleteLeg2",
    "X86Tab",
    "X86TextModel",
    "X86ExecBridge",
    "X86DecodeExec",
)

REQUIRED_AXIOM_THEOREMS = (
    "X86Tab.x86_decode_prefix_agree",
    "X86Tab.x86_decode_sound_of_tab",
    "X86Tab.x86_decode_complete_of_tab",
    "X86Tab.x86_decode_zero_iff_of_tab",
    "X86TextModel.x86DecodeVerdict_sound_of_tab",
    "X86OneBridge.f0_gives",
    "X86OneBridge.f6_gives_shifted",
    "X86ExecBridge.f0_gives",
    "X86DecodeExec.one_observed",
    "X86DecodeExec.one_certify",
    "X86DecodeExec.one_receive",
    "X86DecodeExec.exec_observed",
    "X86DecodeExec.exec_certify",
    "X86DecodeExec.exec_receive",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lake():
    lake = shutil.which("lake")
    if lake:
        return lake
    cand = Path.home() / ".elan" / "bin" / "lake"
    return str(cand) if cand.is_file() else None


def _collect_core_deps():
    seen = set()
    core_mods = []

    def walk(mod):
        if mod in seen:
            return
        seen.add(mod)
        for d, is_core in ((HERE, False), (PROOF_CORE, True)):
            p = d / f"{mod}.lean"
            if p.is_file():
                for dep in re.findall(r"^import\s+(\w+)", p.read_text(encoding="utf-8"), flags=re.M):
                    walk(dep)
                if is_core:
                    core_mods.append(mod)
                return

    walk("X86DecodeExec")
    return core_mods


def _local_deps(mod):
    p = HERE / f"{mod}.lean"
    deps = []
    for dep in re.findall(r"^import\s+(\w+)", p.read_text(encoding="utf-8"), flags=re.M):
        if (HERE / f"{dep}.lean").is_file():
            deps.append(dep)
    return deps


def _build_layers():
    deps = {m: set(_local_deps(m)) & set(LEAN_MODULES) for m in LEAN_MODULES}
    done = set()
    layers = []
    remaining = list(LEAN_MODULES)
    while remaining:
        ready = [m for m in remaining if deps[m] <= done]
        if not ready:
            raise RuntimeError(f"cyclic local Lean imports among: {remaining}")
        layers.append(tuple(ready))
        done.update(ready)
        remaining = [m for m in remaining if m not in done]
    return tuple(layers)


def check_axioms(output):
    found = {}
    for line in output.splitlines():
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        if m:
            ax = {a.strip() for a in m.group(2).split(",") if a.strip()}
            found[m.group(1)] = ax
    for thm in REQUIRED_AXIOM_THEOREMS:
        if thm not in found:
            raise RuntimeError(f"missing `#print axioms` output for {thm}")
        extra = found[thm] - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(f"{thm} depends on disallowed axioms: {sorted(extra)}")


def build_lean_modules(*, force=False):
    lake = find_lake()
    if not lake:
        raise RuntimeError("Lean `lake` not found on PATH or ~/.elan/bin/lake")
    libdir = PROOF_CORE / ".lake" / "build" / "lib" / "lean"
    ir_dir = PROOF_CORE / ".lake" / "build" / "ir"
    native_dir = PROOF_CORE / ".lake" / "build" / "x86_decode_native"
    native_dir.mkdir(parents=True, exist_ok=True)
    receipt_bin = native_dir / "x86-decode-receipt"

    core_mods = _collect_core_deps()
    stale_core = [
        m for m in core_mods
        if not (ir_dir / f"{m}.c.o.export").is_file()
        or ((libdir / f"{m}.olean").is_file()
            and (ir_dir / f"{m}.c.o.export").stat().st_mtime < (libdir / f"{m}.olean").stat().st_mtime)
    ]
    rebuilt = False
    if stale_core:
        r = subprocess.run(
            [lake, "build", *(f"+{m}:c.o.export" for m in stale_core)],
            cwd=PROOF_CORE, capture_output=True, text=True,
        )
        if r.returncode != 0:
            raise RuntimeError(f"lake build c.o.export failed:\n{r.stdout}\n{r.stderr}")
        rebuilt = True
    core_objs = [str(ir_dir / f"{m}.c.o.export") for m in core_mods]
    core_mtime = max(
        (p.stat().st_mtime for m in core_mods
         for p in (libdir / f"{m}.olean", ir_dir / f"{m}.c.o.export") if p.is_file()),
        default=0.0,
    )

    mtimes = {}
    last_out = ""

    def compile_lean_one(mod):
        src = HERE / f"{mod}.lean"
        target = libdir / f"{mod}.olean"
        c_file = native_dir / f"{mod}.c"
        imp_core = [
            m for m in re.findall(r"^import\s+([A-Za-z0-9_]+)", src.read_text(encoding="utf-8"), re.M)
            if (libdir / f"{m}.olean").is_file() and m not in LEAN_MODULES
        ]
        dep_mtime = max(
            [src.stat().st_mtime]
            + [mtimes.get(d, 0.0) for d in _local_deps(mod)]
            + [(libdir / f"{m}.olean").stat().st_mtime for m in imp_core]
        )
        need_lean = (
            force
            or not target.exists()
            or not c_file.exists()
            or target.stat().st_mtime < dep_mtime
            or c_file.stat().st_mtime < dep_mtime
        )
        out = ""
        did = False
        if need_lean:
            r = subprocess.run(
                [lake, "env", "lean", "-R", str(HERE), "-o", str(target), "-c", str(c_file), str(src)],
                cwd=PROOF_CORE, capture_output=True, text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"Lean compile failed for {mod}.lean:\n{r.stdout}\n{r.stderr}")
            out = r.stdout + "\n" + r.stderr
            did = True
        elif mod == "X86DecodeExec":
            r = subprocess.run(
                [lake, "env", "lean", "-R", str(HERE), str(src)],
                cwd=PROOF_CORE, capture_output=True, text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"Lean axiom check failed:\n{r.stdout}\n{r.stderr}")
            out = r.stdout + "\n" + r.stderr
        return mod, target.stat().st_mtime, did, out

    for layer in _build_layers():
        if len(layer) == 1:
            mod, mt, did, out = compile_lean_one(layer[0])
            mtimes[mod] = mt
            rebuilt = rebuilt or did
            if mod == "X86DecodeExec":
                last_out = out
        else:
            with ThreadPoolExecutor(max_workers=len(layer)) as pool:
                for mod, mt, did, out in pool.map(compile_lean_one, layer):
                    mtimes[mod] = mt
                    rebuilt = rebuilt or did
                    if mod == "X86DecodeExec":
                        last_out = out

    check_axioms(last_out)

    def compile_c_one(mod):
        c_file = native_dir / f"{mod}.c"
        o_file = native_dir / f"{mod}.o"
        if force or not o_file.exists() or o_file.stat().st_mtime < c_file.stat().st_mtime:
            r = subprocess.run(
                [lake, "env", "leanc", "-c", "-O2", "-o", str(o_file), str(c_file)],
                cwd=PROOF_CORE, capture_output=True, text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"leanc compile failed for {mod}.c:\n{r.stdout}\n{r.stderr}")
            return str(o_file), True
        return str(o_file), False

    dec_objs = []
    with ThreadPoolExecutor(max_workers=min(8, len(LEAN_MODULES))) as pool:
        for obj_p, did in pool.map(compile_c_one, LEAN_MODULES):
            dec_objs.append(obj_p)
            rebuilt = rebuilt or did

    rsp_path = PROOF_CORE / ".lake" / "build" / "bin" / "odeverify.rsp"
    link_flags = [
        ln.strip().strip('"')
        for ln in rsp_path.read_text(encoding="utf-8").splitlines()
        if ln.strip() and not ln.strip().strip('"').endswith(".c.o.export")
    ]
    if force or rebuilt or not receipt_bin.exists() or receipt_bin.stat().st_mtime < core_mtime:
        r = subprocess.run(
            [lake, "env", "leanc", "-o", str(receipt_bin), *dec_objs, *core_objs, *link_flags],
            cwd=PROOF_CORE, capture_output=True, text=True,
        )
        if r.returncode != 0:
            raise RuntimeError(f"leanc link failed for x86-decode-receipt:\n{r.stdout}\n{r.stderr}")
    return receipt_bin


def decode_one_job(obj_path, tmp_dir):
    raw = Path(obj_path).read_bytes()
    elf = ode_audit.parse_elf64(raw)
    target = elf["target"]
    arch = "arm64" if target == "arm64" else "x86_64"
    ocl_text = elf["by_name"][".accord"][0]["body"].decode("utf-8")
    p_order, helper_spec, raw_proof = ode_audit.split_proof_bundle(ode_audit.embedded_proof(elf))
    sym = p_order[-1]
    named_ocl = ocl_text.replace("contract (", f"contract {sym} (", 1)
    full_spec = (helper_spec + "\n\n" if helper_spec.strip() else "") + named_ocl
    snap = Path(tmp_dir) / "one.o"
    snap.write_bytes(raw)
    stmt_lines = statement.statement(full_spec, [(str(snap), s) for s in p_order])
    table = statement.table_of(stmt_lines)
    return arch, sym, table, statement.record_text(stmt_lines), raw_proof


def decode_exec_job(bin_path, carol_ocl_bytes, tmp_dir):
    raw = Path(bin_path).read_bytes()
    elf = ode_exec.parse_elf64_exec(raw)
    target = elf["target"]
    arch = "arm64" if target == "arm64" else "x86_64"
    emb_ocl = elf["by_name"][".accord"][0]["body"]
    raw_pf = ode_audit.embedded_proof(elf)
    p_order, helper_spec, raw_proof = ode_audit.split_proof_bundle(raw_pf)
    pure_order = [s for s in p_order if s != "_start"]
    snap = Path(tmp_dir) / "exec.bin"
    snap.write_bytes(raw)
    if target == "arm64":
        start_rows = arm64_obj.read_with_needs(str(snap), "_start")
    else:
        start_rows, _ = kdecode.read_exec_entry_with_needs(str(snap), "_start", 0, 0)
    carol_defs_txt, carol_def_names = ode_exec._extract_carol_defs_ode2(carol_ocl_bytes.decode("utf-8"))
    full_pure_spec = (carol_defs_txt + "\n\n" if carol_defs_txt.strip() else "") + helper_spec
    raw_stmt = statement.statement(full_pure_spec, [(str(snap), s) for s in pure_order])
    stmt_lines = [
        ln for ln in raw_stmt
        if not (ln.startswith("def ") and len(ln.split()) >= 2 and ln.split()[1] in carol_def_names)
    ]
    stmt_lines.extend(ode_exec.entry_lines(target, start_rows))
    table = statement.table_of(stmt_lines)
    return arch, table, emb_ocl, statement.record_text(stmt_lines), raw_proof


def _mutate_stmt_def(stmt_text, fn_name):
    out = []
    changed = False
    prefix = f"def {fn_name} "
    for ln in stmt_text.splitlines():
        if not changed and ln.startswith(prefix):
            lhs, rhs = ln.split(" = ", 1)
            m = re.search(r"\(num (\d+)\)", rhs)
            assert m, f"no (num ...) in {fn_name}"
            n = int(m.group(1))
            rhs = rhs[:m.start()] + f"(num {n + 1})" + rhs[m.end():]
            out.append(f"{lhs} = {rhs}")
            changed = True
        else:
            out.append(ln)
    assert changed, f"did not find {prefix}"
    return "\n".join(out) + "\n"


def _mutate_ocl_def(ocl_text, fn_name):
    pat = re.compile(rf"(spec fn {re.escape(fn_name)}\b[^{{]*\{{)(.*?)(\n\}})", re.S)
    m = pat.search(ocl_text)
    assert m, f"could not find spec fn {fn_name}"
    body = m.group(2)
    nm = re.search(r"\b(\d+)\b", body)
    assert nm, f"no integer literal in spec fn {fn_name}"
    val = int(nm.group(1))
    new_body = body[:nm.start()] + str(val + 1) + body[nm.end():]
    return ocl_text[:m.start(2)] + new_body + ocl_text[m.end(2):]


def _mutate_proof_section(proof_bytes, which):
    txt = proof_bytes.decode("utf-8")
    lines = txt.splitlines(keepends=True)
    if which == "one":
        return "".join(lines[:-2]).encode("utf-8")
    idx_start = next(i for i, ln in enumerate(lines) if ln.strip() == "for _start")
    if which == "pure":
        return "".join(lines[:2] + lines[idx_start:]).encode("utf-8")
    if which == "start":
        return "".join(lines[:-2]).encode("utf-8")
    raise ValueError(which)


def run_receipt(one_obj_path, exec_bin_path, *, controls=False, rebuild=False):
    exec_ocl_bytes = CAROL_EXEC_OCL.read_bytes()
    exec_ocl_text = exec_ocl_bytes.decode("utf-8")
    tab_text = X86_TAB.read_text(encoding="utf-8")

    # 1. Dual-verifier audits on both artifacts.
    o_res = ode_audit.audit_binary(str(one_obj_path), expect_contract=ONE_CID, verifier="both")
    if o_res["verdict"] != "shown":
        raise RuntimeError(f"one dual-verifier audit failed: {o_res}")
    e_res = ode_exec.audit_executable(str(exec_bin_path), expect_ocl_path=str(CAROL_EXEC_OCL), verifier="both")
    if e_res["verdict"] != "shown":
        raise RuntimeError(f"exec dual-verifier audit failed: {e_res}")
    if e_res["contract_b32"] != EXEC_CID:
        raise RuntimeError(f"exec contract ID mismatch: {e_res['contract_b32']} != {EXEC_CID}")

    # 2. Build/verify Lean modules + link native x86-decode-receipt binary.
    receipt_bin = build_lean_modules(force=rebuild)

    with tempfile.TemporaryDirectory(prefix="x86-decode-recv-") as td:
        tdir = Path(td)
        o_arch, o_sym, o_table, o_stmt, o_proof = decode_one_job(one_obj_path, tdir)
        e_arch, e_table, e_emb, e_stmt, e_proof = decode_exec_job(exec_bin_path, exec_ocl_bytes, tdir)
        if o_arch != e_arch:
            raise RuntimeError(f"architecture mismatch: one={o_arch}, exec={e_arch}")
        if o_sym != ONE_SYM:
            raise RuntimeError(f"wrong one symbol: {o_sym}")
        assert str(o_table) == str(e_table), f"table mismatch: {o_table} vs {e_table}"
        table_p = Path(e_table)

        tab_p = tdir / "x86.tab"
        tab_p.write_text(tab_text, encoding="utf-8")
        o_stmt_p = tdir / "one.stmt"
        o_stmt_p.write_text(o_stmt, encoding="utf-8")
        o_pf_p = tdir / "one.proof"
        o_pf_p.write_bytes(o_proof)

        e_exp_p = tdir / "exec_exp.acc"
        e_exp_p.write_bytes(exec_ocl_bytes)
        e_emb_p = tdir / "exec_emb.acc"
        e_emb_p.write_bytes(e_emb)
        e_stmt_p = tdir / "exec.stmt"
        e_stmt_p.write_text(e_stmt, encoding="utf-8")
        e_pf_p = tdir / "exec.proof"
        e_pf_p.write_bytes(e_proof)

        rows = [
            f"one\tone_main\t{tab_p}\t{o_sym}\t{o_stmt_p}\t{o_pf_p}",
            f"exec\texec_main\t{tab_p}\t{e_exp_p}\t{e_emb_p}\t{e_stmt_p}\t{e_pf_p}",
        ]
        ctrl_labels = []

        if controls:
            def add_one_ctrl(lbl, *, tab_t=None, sym=None, stmt_t=None, pf_b=None):
                ctrl_labels.append(lbl)
                tp = tab_p
                if tab_t is not None:
                    tp = tdir / f"{lbl}.tab"
                    tp.write_text(tab_t, encoding="utf-8")
                sp = o_stmt_p
                if stmt_t is not None:
                    sp = tdir / f"{lbl}.stmt"
                    sp.write_text(stmt_t, encoding="utf-8")
                pp = o_pf_p
                if pf_b is not None:
                    pp = tdir / f"{lbl}.proof"
                    pp.write_bytes(pf_b)
                rows.append(f"one\t{lbl}\t{tp}\t{sym or o_sym}\t{sp}\t{pp}")

            def add_exec_ctrl(lbl, *, tab_t=None, exp_b=None, emb_b=None, pf_b=None):
                ctrl_labels.append(lbl)
                tp = tab_p
                if tab_t is not None:
                    tp = tdir / f"{lbl}.tab"
                    tp.write_text(tab_t, encoding="utf-8")
                ep = e_exp_p
                if exp_b is not None:
                    ep = tdir / f"{lbl}_exp.acc"
                    ep.write_bytes(exp_b)
                mp = e_emb_p
                if emb_b is not None:
                    mp = tdir / f"{lbl}_emb.acc"
                    mp.write_bytes(emb_b)
                pp = e_pf_p
                if pf_b is not None:
                    pp = tdir / f"{lbl}.proof"
                    pp.write_bytes(pf_b)
                rows.append(f"exec\t{lbl}\t{tp}\t{ep}\t{mp}\t{e_stmt_p}\t{pp}")

            # Live core/x86.tab mutations (3 on one + 3 on exec = 6 controls!)
            tab_op_flip = tab_text.replace("= REX.W 01 /r", "= REX.W 02 /r", 1)
            assert tab_op_flip != tab_text
            tab_drop_way = "\n".join(
                ln for ln in tab_text.splitlines()
                if "EVEX.512.66.0F3A.W0 43 /r cb" not in ln
            ) + "\n"
            assert tab_drop_way != tab_text
            tab_need_flip = tab_text.replace("needs=avx512", "needs=avx2", 1)
            assert tab_need_flip != tab_text
            add_one_ctrl("ctrl_tab_opcode_flip_one", tab_t=tab_op_flip)
            add_one_ctrl("ctrl_tab_drop_way_one", tab_t=tab_drop_way)
            add_one_ctrl("ctrl_tab_need_flip_one", tab_t=tab_need_flip)
            add_exec_ctrl("ctrl_tab_opcode_flip_exec", tab_t=tab_op_flip)
            add_exec_ctrl("ctrl_tab_drop_way_exec", tab_t=tab_drop_way)
            add_exec_ctrl("ctrl_tab_need_flip_exec", tab_t=tab_need_flip)

            # All 24 x86_decode_one canonical equations (f0..f23)
            for idx in range(24):
                add_one_ctrl(f"ctrl_one_def_f{idx}", stmt_t=_mutate_stmt_def(o_stmt, f"f{idx}"))
            # x86_decode_one contract bounds, linpre, retbelow, stack, and proof (5 controls)
            # Mutate the final entry function (`ode_zbkq7szk...`), not an earlier helper.
            fn_marker = f"\nfn {o_sym}\n"
            fn_pos = o_stmt.rfind(fn_marker)
            assert fn_pos >= 0, f"did not find {fn_marker!r}"
            o_head, o_entry = o_stmt[:fn_pos], o_stmt[fn_pos:]
            m_bd = o_head + o_entry.replace("below a0_len 1769473", "below a0_len 1769472", 1)
            assert m_bd != o_stmt
            m_lp = o_head + o_entry.replace("linpre 0 a0_len 1 a1 -1", "linpre 1 a0_len 1 a1 -1", 1)
            assert m_lp != o_stmt
            m_rb = o_head + o_entry.replace("retbelow 16777216", "retbelow 16777215", 1)
            assert m_rb != o_stmt
            m_st = o_head + o_entry.replace("stack 640", "stack 641", 1)
            assert m_st != o_stmt
            add_one_ctrl("ctrl_one_bound", stmt_t=m_bd)
            add_one_ctrl("ctrl_one_linpre", stmt_t=m_lp)
            add_one_ctrl("ctrl_one_retbelow", stmt_t=m_rb)
            add_one_ctrl("ctrl_one_stack", stmt_t=m_st)
            add_one_ctrl("ctrl_one_proof", pf_b=_mutate_proof_section(o_proof, "one"))

            # All 44 carol_x86_decode.acc canonical equations (f0..f43)
            for idx in range(44):
                mut = _mutate_ocl_def(exec_ocl_text, f"f{idx}").encode("utf-8")
                add_exec_ctrl(f"ctrl_exec_def_f{idx}", exp_b=mut, emb_b=mut)
            # Exec header / embedded-ocl / proof controls (6 controls)
            mut_max = exec_ocl_text.replace("stdin.len <= 1769472", "stdin.len <= 1769471", 1).encode("utf-8")
            add_exec_ctrl("ctrl_exec_max_stdin", exp_b=mut_max, emb_b=mut_max)
            mut_stk = exec_ocl_text.replace("stack(1777664)", "stack(1777680)", 1).encode("utf-8")
            add_exec_ctrl("ctrl_exec_stack", exp_b=mut_stk, emb_b=mut_stk)
            mut_needs = exec_ocl_text.replace("stack(1777664)", "needs(avx2) stack(1777664)", 1).encode("utf-8")
            add_exec_ctrl("ctrl_exec_needs", exp_b=mut_needs, emb_b=mut_needs)
            add_exec_ctrl("ctrl_exec_ocl_mismatch", emb_b=exec_ocl_bytes + b" ")
            add_exec_ctrl("ctrl_exec_pure_proof", pf_b=_mutate_proof_section(e_proof, "pure"))
            add_exec_ctrl("ctrl_exec_start_proof", pf_b=_mutate_proof_section(e_proof, "start"))

        manifest_p = tdir / "manifest.tsv"
        manifest_p.write_text("\n".join(rows) + "\n", encoding="utf-8")
        r = subprocess.run(
            [str(receipt_bin), str(table_p), o_arch, str(manifest_p)],
            cwd=PROOF_CORE, capture_output=True, text=True,
        )
        verdicts = {}
        for ln in r.stdout.splitlines():
            if "\t" in ln:
                k, v = ln.split("\t", 1)
                verdicts[k] = v
        if verdicts.get("one_main") != "x86_decode_one matches":
            raise RuntimeError(f"one_main failed: {verdicts.get('one_main')}\n{r.stderr}")
        if verdicts.get("exec_main") != "x86_decode_exec matches":
            raise RuntimeError(f"exec_main failed: {verdicts.get('exec_main')}\n{r.stderr}")
        failed_ctrls = [c for c in ctrl_labels if not verdicts.get(c, "").startswith("different ")]
        if failed_ctrls:
            raise RuntimeError(f"controls were NOT refused: {failed_ctrls}\n{verdicts}")
        return {
            "arch": o_arch,
            "one_audit": o_res,
            "exec_audit": e_res,
            "controls_total": len(ctrl_labels),
            "controls_refused": len(ctrl_labels) - len(failed_ctrls),
        }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("one_obj", help="Packed x86_decode.o object")
    ap.add_argument("exec_bin", help="Linked x86-decode-check static ELF64 executable")
    ap.add_argument("--controls", action="store_true", help="Run all 85 negative controls")
    ap.add_argument("--rebuild", action="store_true", help="Force rebuild of Lean modules & native receipt")
    args = ap.parse_args()
    res = run_receipt(args.one_obj, args.exec_bin, controls=args.controls, rebuild=args.rebuild)
    print(f"arch={res['arch']} one=shown exec=shown lean_receipt=OK controls={res['controls_refused']}/{res['controls_total']}")


if __name__ == "__main__":
    main()
