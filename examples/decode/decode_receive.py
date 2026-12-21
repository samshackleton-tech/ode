#!/usr/bin/env python3
"""Carol's recipient receipt for `arm64_decode.o` and standalone zero-libc `arm64-decode-check`.

1. Audits both the `arm64_decode_word` ELF64 object (`xnm6bewo...`) and the standalone static
   Linux ELF64 executable `arm64-decode-check` (`jghzchug...`) with both `odeverify` and
   `ode-verify2` against Carol's pinned contracts.
2. Compiles all 7 Lean 4 modules in `examples/decode/`, verifies all 12 exported theorems
   depend strictly on `[propext, Classical.choice, Quot.sound]`, and links the native
   `decode-receipt` binary.
3. Runs `decode-receipt` directly on the live `arm64/arm64.tab` bytes, Carol's `.acc` bytes,
   embedded `.accord` bytes, decoded statements, and embedded `.accord.proof` certificates
   (zero compiler, zero prover, zero execution of submitted machine code).
4. With `--controls`, mutates `arm64/arm64.tab` itself, all 14 word equations, all 25 exec
   equations, bounds, stack budgets, `needs(...)`, `.accord` bytes, library proofs, pure-callee
   proofs, and `_start` proofs (52 controls per ISA), requiring every control to be refused.
"""
import argparse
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

WORD_CID = "eb3fhwr2kv3zvj32xx665msn67ijr7rxrrukefwb3r5ne5p3o4ca"
WORD_SYM = "accord_" + WORD_CID
WORD_OCL = HERE / "orders" / f"{WORD_CID}.acc"
EXEC_CID = "mdmzznj7cerk65mlcqwqz54qinezria43dsnhvwdv3ihi7har57q"
CAROL_EXEC_OCL = HERE / "carol_arm64_decode.acc"
ARM64_TAB = ROOT / "arm64" / "arm64.tab"

LEAN_MODULES = (
    "DecodeEval",
    "Arm64Tab",
    "Arm64TextModel",
    "Arm64DecodeDefs",
    "Arm64DecodeBridge",
    "Arm64ExecBridge",
    "Arm64DecodeExec",
)

REQUIRED_AXIOM_THEOREMS = (
    "Arm64Tab.arm64_decode_word_sound_of_tab",
    "Arm64Tab.rows_pairwise_disjoint",
    "Arm64Tab.decode_encode_roundtrip",
    "Arm64TextModel.arm64DecodeVerdict_sound_of_tab",
    "Arm64WordBridge.f0_gives",
    "Arm64ExecBridge.f0_gives",
    "Arm64DecodeExec.word_observed",
    "Arm64DecodeExec.word_certify",
    "Arm64DecodeExec.word_receive",
    "Arm64DecodeExec.exec_observed",
    "Arm64DecodeExec.exec_certify",
    "Arm64DecodeExec.exec_receive",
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
    walk("Arm64DecodeExec")
    return core_mods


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
    native_dir = PROOF_CORE / ".lake" / "build" / "decode_native"
    native_dir.mkdir(parents=True, exist_ok=True)
    receipt_bin = native_dir / "decode-receipt"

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

    prev_mtime = 0.0
    last_out = ""
    dec_objs = []
    for mod in LEAN_MODULES:
        src = HERE / f"{mod}.lean"
        target = libdir / f"{mod}.olean"
        c_file = native_dir / f"{mod}.c"
        o_file = native_dir / f"{mod}.o"
        src_mtime = src.stat().st_mtime
        imp_core = [
            m for m in re.findall(r"^import\s+([A-Za-z0-9_]+)", src.read_text(encoding="utf-8"), re.M)
            if (libdir / f"{m}.olean").is_file() and m not in LEAN_MODULES
        ]
        mod_dep = max([src_mtime, prev_mtime] + [(libdir / f"{m}.olean").stat().st_mtime for m in imp_core])
        need_lean = (
            force
            or not target.exists()
            or not c_file.exists()
            or target.stat().st_mtime < mod_dep
            or c_file.stat().st_mtime < mod_dep
        )
        if need_lean:
            r = subprocess.run(
                [lake, "env", "lean", "-R", str(HERE), "-o", str(target), "-c", str(c_file), str(src)],
                cwd=PROOF_CORE, capture_output=True, text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"Lean compile failed for {mod}.lean:\n{r.stdout}\n{r.stderr}")
            last_out = r.stdout + "\n" + r.stderr
            rebuilt = True
        elif mod == "Arm64DecodeExec":
            r = subprocess.run(
                [lake, "env", "lean", "-R", str(HERE), str(src)],
                cwd=PROOF_CORE, capture_output=True, text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"Lean axiom check failed:\n{r.stdout}\n{r.stderr}")
            last_out = r.stdout + "\n" + r.stderr
        if force or not o_file.exists() or o_file.stat().st_mtime < c_file.stat().st_mtime:
            r = subprocess.run(
                [lake, "env", "leanc", "-c", "-O2", "-o", str(o_file), str(c_file)],
                cwd=PROOF_CORE, capture_output=True, text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"leanc compile failed for {mod}.c:\n{r.stdout}\n{r.stderr}")
            rebuilt = True
        dec_objs.append(str(o_file))
        prev_mtime = max(prev_mtime, target.stat().st_mtime)
    check_axioms(last_out)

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
            raise RuntimeError(f"leanc link failed for decode-receipt:\n{r.stdout}\n{r.stderr}")
    return receipt_bin


def decode_word_job(obj_path, tmp_dir):
    raw = Path(obj_path).read_bytes()
    elf = ode_audit.parse_elf64(raw)
    target = elf["target"]
    arch = "arm64" if target == "arm64" else "x86_64"
    ocl_text = elf["by_name"][".accord"][0]["body"].decode("utf-8")
    p_order, helper_spec, raw_proof = ode_audit.split_proof_bundle(ode_audit.embedded_proof(elf))
    sym = p_order[-1]
    named_ocl = ocl_text.replace("contract (", f"contract {sym} (", 1)
    full_spec = (helper_spec + "\n\n" if helper_spec.strip() else "") + named_ocl
    snap = Path(tmp_dir) / "word.o"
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
    if which == "word":
        # Drop proof lines from the final `for ...` section.
        return "".join(lines[:-2]).encode("utf-8")
    idx_start = next(i for i, ln in enumerate(lines) if ln.strip() == "for _start")
    if which == "pure":
        return "".join(lines[:2] + lines[idx_start:]).encode("utf-8")
    if which == "start":
        return "".join(lines[:-2]).encode("utf-8")
    raise ValueError(which)


def run_receipt(word_obj_path, exec_bin_path, *, controls=False, rebuild=False):
    exec_ocl_bytes = CAROL_EXEC_OCL.read_bytes()
    exec_ocl_text = exec_ocl_bytes.decode("utf-8")
    tab_text = ARM64_TAB.read_text(encoding="utf-8")

    # 1. Dual-verifier audits on both artifacts.
    w_res = ode_audit.audit_binary(str(word_obj_path), expect_contract=WORD_CID, verifier="both")
    if w_res["verdict"] != "shown":
        raise RuntimeError(f"word dual-verifier audit failed: {w_res}")
    e_res = ode_exec.audit_executable(str(exec_bin_path), expect_ocl_path=str(CAROL_EXEC_OCL), verifier="both")
    if e_res["verdict"] != "shown":
        raise RuntimeError(f"exec dual-verifier audit failed: {e_res}")
    if e_res["contract_b32"] != EXEC_CID:
        raise RuntimeError(f"exec contract ID mismatch: {e_res['contract_b32']} != {EXEC_CID}")

    # 2. Build/verify Lean modules + link native decode-receipt binary.
    receipt_bin = build_lean_modules(force=rebuild)

    with tempfile.TemporaryDirectory(prefix="decode-recv-") as td:
        tdir = Path(td)
        w_arch, w_sym, w_table, w_stmt, w_proof = decode_word_job(word_obj_path, tdir)
        e_arch, e_table, e_emb, e_stmt, e_proof = decode_exec_job(exec_bin_path, exec_ocl_bytes, tdir)
        if w_arch != e_arch:
            raise RuntimeError(f"architecture mismatch: word={w_arch}, exec={e_arch}")
        if w_sym != WORD_SYM:
            raise RuntimeError(f"wrong word symbol: {w_sym}")
        assert str(w_table) == str(e_table), f"table mismatch: {w_table} vs {e_table}"
        table_p = Path(e_table)

        tab_p = tdir / "arm64.tab"
        tab_p.write_text(tab_text, encoding="utf-8")
        w_stmt_p = tdir / "word.stmt"
        w_stmt_p.write_text(w_stmt, encoding="utf-8")
        w_pf_p = tdir / "word.proof"
        w_pf_p.write_bytes(w_proof)

        e_exp_p = tdir / "exec_exp.acc"
        e_exp_p.write_bytes(exec_ocl_bytes)
        e_emb_p = tdir / "exec_emb.acc"
        e_emb_p.write_bytes(e_emb)
        e_stmt_p = tdir / "exec.stmt"
        e_stmt_p.write_text(e_stmt, encoding="utf-8")
        e_pf_p = tdir / "exec.proof"
        e_pf_p.write_bytes(e_proof)

        rows = [
            f"word\tword_main\t{tab_p}\t{w_sym}\t{w_stmt_p}\t{w_pf_p}",
            f"exec\texec_main\t{tab_p}\t{e_exp_p}\t{e_emb_p}\t{e_stmt_p}\t{e_pf_p}",
        ]
        ctrl_labels = []

        if controls:
            def add_word_ctrl(lbl, *, tab_t=None, sym=None, stmt_t=None, pf_b=None):
                ctrl_labels.append(lbl)
                tp = tab_p
                if tab_t is not None:
                    tp = tdir / f"{lbl}.tab"
                    tp.write_text(tab_t, encoding="utf-8")
                sp = w_stmt_p
                if stmt_t is not None:
                    sp = tdir / f"{lbl}.stmt"
                    sp.write_text(stmt_t, encoding="utf-8")
                pp = w_pf_p
                if pf_b is not None:
                    pp = tdir / f"{lbl}.proof"
                    pp.write_bytes(pf_b)
                rows.append(f"word\t{lbl}\t{tp}\t{sym or w_sym}\t{sp}\t{pp}")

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

            # Live arm64/arm64.tab mutations (3 controls on word + 2 on exec = 5 controls!)
            tab_bit_flip = tab_text.replace("= 1 01 01010 00 0 SSSSS 000000 11111 DDDDD",
                                            "= 1 01 01010 00 1 SSSSS 000000 11111 DDDDD", 1)
            assert tab_bit_flip != tab_text
            tab_drop_row = "\n".join(ln for ln in tab_text.splitlines() if not ln.startswith("xar_2d")) + "\n"
            tab_need_flip = tab_text.replace("needs=sha2", "needs=sha3", 1)
            assert tab_need_flip != tab_text
            add_word_ctrl("ctrl_tab_bit_flip_word", tab_t=tab_bit_flip)
            add_word_ctrl("ctrl_tab_drop_xar_word", tab_t=tab_drop_row)
            add_word_ctrl("ctrl_tab_need_flip_word", tab_t=tab_need_flip)
            add_exec_ctrl("ctrl_tab_bit_flip_exec", tab_t=tab_bit_flip)
            add_exec_ctrl("ctrl_tab_drop_xar_exec", tab_t=tab_drop_row)

            # All 14 word canonical equations (f0..f13)
            for idx in range(14):
                add_word_ctrl(f"ctrl_word_def_f{idx}", stmt_t=_mutate_stmt_def(w_stmt, f"f{idx}"))
            # Word contract bound, stack, and proof mutations (3 controls)
            add_word_ctrl("ctrl_word_bound", stmt_t=w_stmt.replace("below a1 4294967296", "below a1 4294967295", 1))
            add_word_ctrl("ctrl_word_stack", stmt_t=w_stmt.replace("stack 256", "stack 512", 1))
            add_word_ctrl("ctrl_word_proof", pf_b=_mutate_proof_section(w_proof, "word"))

            # All 25 exec canonical equations (f0..f24)
            for idx in range(25):
                mut = _mutate_ocl_def(exec_ocl_text, f"f{idx}").encode("utf-8")
                add_exec_ctrl(f"ctrl_exec_def_f{idx}", exp_b=mut, emb_b=mut)
            # Exec header / embedded-ocl / proof controls (5 controls)
            mut_max = exec_ocl_text.replace("stdin.len <= 1769472", "stdin.len <= 1769471", 1).encode("utf-8")
            add_exec_ctrl("ctrl_exec_max_stdin", exp_b=mut_max, emb_b=mut_max)
            mut_stk = exec_ocl_text.replace("stack(1777664)", "stack(1777665)", 1).encode("utf-8")
            add_exec_ctrl("ctrl_exec_stack", exp_b=mut_stk, emb_b=mut_stk)
            mut_needs = exec_ocl_text.replace("stack(1777664)", "needs(avx) stack(1777664)", 1).encode("utf-8")
            add_exec_ctrl("ctrl_exec_needs", exp_b=mut_needs, emb_b=mut_needs)
            add_exec_ctrl("ctrl_exec_ocl_mismatch", emb_b=exec_ocl_bytes + b" ")
            add_exec_ctrl("ctrl_exec_pure_proof", pf_b=_mutate_proof_section(e_proof, "pure"))
            add_exec_ctrl("ctrl_exec_start_proof", pf_b=_mutate_proof_section(e_proof, "start"))

        manifest_p = tdir / "manifest.tsv"
        manifest_p.write_text("\n".join(rows) + "\n", encoding="utf-8")
        r = subprocess.run(
            [str(receipt_bin), str(table_p), w_arch, str(manifest_p)],
            cwd=PROOF_CORE, capture_output=True, text=True,
        )
        verdicts = {}
        for ln in r.stdout.splitlines():
            if "\t" in ln:
                k, v = ln.split("\t", 1)
                verdicts[k] = v
        if verdicts.get("word_main") != "arm64_decode_word matches":
            raise RuntimeError(f"word_main failed: {verdicts.get('word_main')}\n{r.stderr}")
        if verdicts.get("exec_main") != "arm64_decode_exec matches":
            raise RuntimeError(f"exec_main failed: {verdicts.get('exec_main')}\n{r.stderr}")
        failed_ctrls = [c for c in ctrl_labels if not verdicts.get(c, "").startswith("different ")]
        if failed_ctrls:
            raise RuntimeError(f"controls were NOT refused: {failed_ctrls}\n{verdicts}")
        return {
            "arch": w_arch,
            "word_audit": w_res,
            "exec_audit": e_res,
            "controls_total": len(ctrl_labels),
            "controls_refused": len(ctrl_labels) - len(failed_ctrls),
        }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("word_obj", help="Packed arm64_decode.o object")
    ap.add_argument("exec_bin", help="Linked arm64-decode-check static ELF64 executable")
    ap.add_argument("--controls", action="store_true", help="Run all 53 negative controls")
    ap.add_argument("--rebuild", action="store_true", help="Force rebuild of Lean modules & native receipt")
    args = ap.parse_args()
    res = run_receipt(args.word_obj, args.exec_bin, controls=args.controls, rebuild=args.rebuild)
    print(f"arch={res['arch']} word=shown exec=shown lean_receipt=OK controls={res['controls_refused']}/{res['controls_total']}")


if __name__ == "__main__":
    main()
