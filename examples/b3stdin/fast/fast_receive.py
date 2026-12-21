#!/usr/bin/env python3
"""Carol's recipient receipt for standalone zero-libc `b3stdin-fast` (x86-64 AVX-512 & AArch64 NEON).

1. Audits the standalone static Linux ELF64 executable (`b3stdin-fast-x86_64` or
   `b3stdin-fast-arm64`) with BOTH `odeverify --exec` and `ode-verify2 --exec` against
   Carol's pinned `.acc` contract.
2. Compiles all 7 Lean 4 modules in `examples/b3stdin/fast/`, verifies all 10 exported
   theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, and links the
   native `fast-b3stdin-receipt` binary.
3. Runs `fast-b3stdin-receipt` directly on Carol's `.acc` bytes, embedded `.accord` bytes,
   decoded statements, and embedded `.accord.proof` certificates (zero compiler, zero prover,
   zero execution of submitted machine code).
4. With `--controls`, mutates every canonical equation (56 on x86-64, 49 on arm64), stack
   budget, `maxStdin`, `needs(...)`, `.accord` bytes, pure-callee proofs, and `_start`
   proofs, requiring every single control to be refused.
"""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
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

CAROL_OCL = {
    "x86_64": HERE / "carol_b3stdin_fast_x86_64.acc",
    "arm64": HERE / "carol_b3stdin_fast_arm64.acc",
}
CAROL_CID = {
    "x86_64": "h3b4pmvndmyl5w2zd7cbfgytk36soxz6zhjuixa2azj7fv5pqheq",
    "arm64": "6xaw5gu3pruexddkuc4trgcgcq24hvpz7pdvkxnpn47l27v4mgcq",
}

LEAN_MODULES = (
    "FastBlakeModel",
    "FastB3Eval",
    "FastB3Defs",
    "FastB3Common",
    "FastB3Arm",
    "FastB3X86",
    "FastB3Exec",
)

REQUIRED_AXIOM_THEOREMS = (
    "FastBlakeModel.vector_blake3_0",
    "FastBlakeModel.vector_blake3_abc",
    "FastBlakeModel.vector_blake3_zeros1025",
    "FastBlakeModel.stepState128_inv",
    "FastBlakeModel.finishState128_eq_serial",
    "FastB3Arm.outExpr_gives",
    "FastB3X86.outExpr_gives",
    "FastB3Exec.exec_observed",
    "FastB3Exec.exec_certify",
    "FastB3Exec.exec_receive",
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

    walk("FastB3Exec")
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
    native_dir = PROOF_CORE / ".lake" / "build" / "fast_b3stdin_native"
    native_dir.mkdir(parents=True, exist_ok=True)
    receipt_bin = native_dir / "fast-b3stdin-receipt"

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
    objs = []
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
        elif mod == "FastB3Exec":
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
        objs.append(str(o_file))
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
            [lake, "env", "leanc", "-o", str(receipt_bin), *objs, *core_objs, *link_flags],
            cwd=PROOF_CORE, capture_output=True, text=True,
        )
        if r.returncode != 0:
            raise RuntimeError(f"leanc link failed for fast-b3stdin-receipt:\n{r.stdout}\n{r.stderr}")
    return receipt_bin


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


def _mutate_ocl_def(ocl_text, fn_name):
    pat = re.compile(rf"(spec fn {re.escape(fn_name)}\b[^{{]*\{{)(.*?)(\n\}})", re.S)
    m = pat.search(ocl_text)
    assert m, f"could not find spec fn {fn_name}"
    body = m.group(2)
    nm = re.search(r"(?<![A-Za-z0-9_])(\d+)(?![A-Za-z0-9_])", body)
    if nm:
        val = int(nm.group(1))
        new_body = body[:nm.start()] + str(val + 1) + body[nm.end():]
    else:
        # Functions with no integer literals (e.g. m4__pairs): alter call or argument subtly.
        if "m4__parents(" in body:
            new_body = body.replace("m4__leaves(src, first)", "m4__leaves(src, first + 1)", 1)
        elif "m3__untranspose4(" in body:
            new_body = body.replace("m3__leaves4(src, first)", "m3__leaves4(src, first + 1)", 1)
        elif "merge4_leaves(" in body:
            new_body = body.replace("root)", "root + 1)", 1)
        elif "put_state(" in body:
            new_body = body.replace("step128_tgt(k)", "step128_tgt(k + 1)", 1)
        elif "chaining_value(" in body:
            new_body = body.replace(", fl)", ", fl + 1)", 1)
        elif "parent_value(" in body:
            new_body = body.replace(", fl)", ", fl + 1)", 1)
        else:
            raise RuntimeError(f"no mutation rule for literal-free fn {fn_name}: {body!r}")
    assert new_body != body, f"mutation was no-op for {fn_name}"
    return ocl_text[:m.start(2)] + new_body + ocl_text[m.end(2):]


def _mutate_proof_section(proof_bytes, which):
    txt = proof_bytes.decode("utf-8")
    lines = txt.splitlines(keepends=True)
    idx_start = next(i for i, ln in enumerate(lines) if ln.strip() == "for _start")
    if which == "pure":
        return "".join(lines[:2] + lines[idx_start:]).encode("utf-8")
    if which == "start":
        return "".join(lines[:-2]).encode("utf-8")
    raise ValueError(which)


def run_receipt(exec_bin_path, *, controls=False, rebuild=False):
    raw = Path(exec_bin_path).read_bytes()
    elf = ode_exec.parse_elf64_exec(raw)
    arch = "arm64" if elf["target"] == "arm64" else "x86_64"
    ocl_path = CAROL_OCL[arch]
    expect_cid = CAROL_CID[arch]
    exec_ocl_bytes = ocl_path.read_bytes()
    exec_ocl_text = exec_ocl_bytes.decode("utf-8")

    # 1. Dual-verifier audit.
    e_res = ode_exec.audit_executable(str(exec_bin_path), expect_ocl_path=str(ocl_path), verifier="both")
    if e_res["verdict"] != "shown":
        raise RuntimeError(f"exec dual-verifier audit failed: {e_res}")
    if e_res["contract_b32"] != expect_cid:
        raise RuntimeError(f"exec contract ID mismatch: {e_res['contract_b32']} != {expect_cid}")

    # 2. Build/verify Lean modules + link native fast-b3stdin-receipt binary.
    receipt_bin = build_lean_modules(force=rebuild)

    with tempfile.TemporaryDirectory(prefix="b3fast-recv-") as td:
        tdir = Path(td)
        e_arch, e_table, e_emb, e_stmt, e_proof = decode_exec_job(exec_bin_path, exec_ocl_bytes, tdir)
        assert e_arch == arch
        table_p = Path(e_table)

        e_exp_p = tdir / "exec.expected.acc"
        e_exp_p.write_bytes(exec_ocl_bytes)
        e_emb_p = tdir / "exec.embedded.acc"
        e_emb_p.write_bytes(e_emb)
        e_stmt_p = tdir / "exec.stmt"
        e_stmt_p.write_text(e_stmt, encoding="utf-8")
        e_proof_p = tdir / "exec.proof"
        e_proof_p.write_bytes(e_proof)

        rows = [f"exec\tpositive_exec\t{e_exp_p}\t{e_emb_p}\t{e_stmt_p}\t{e_proof_p}"]
        expect_refused = []

        if controls:
            # Mutate every single canonical spec fn in Carol's .acc.
            ocl_fns = re.findall(r"^spec fn (\w+)\s*\(", exec_ocl_text, flags=re.M)
            for idx, fn in enumerate(ocl_fns):
                m_txt = _mutate_ocl_def(exec_ocl_text, fn)
                p = tdir / f"ctrl_eq_{idx}_{fn}.acc"
                p.write_text(m_txt, encoding="utf-8")
                lbl = f"ctrl_eq_{fn}"
                rows.append(f"exec\t{lbl}\t{p}\t{p}\t{e_stmt_p}\t{e_proof_p}")
                expect_refused.append((lbl, "different equations"))

            # Header mutations: stack, maxStdin, needs.
            hdr_cases = [
                ("ctrl_hdr_stack", exec_ocl_text.replace("stack(163840)", "stack(163856)", 1), "different header"),
                ("ctrl_hdr_maxstdin", exec_ocl_text.replace("18446744073709551615", "18446744073709551614", 1), "different header"),
            ]
            if arch == "x86_64":
                hdr_cases.append(("ctrl_hdr_needs", exec_ocl_text.replace("needs(avx512)", "needs(avx2)", 1), "different header"))
            else:
                hdr_cases.append(("ctrl_hdr_needs", exec_ocl_text.replace("stack(163840)", "stack(163840)\n    needs(sha3)", 1), "different header"))
            for lbl, m_txt, want in hdr_cases:
                p = tdir / f"{lbl}.acc"
                p.write_text(m_txt, encoding="utf-8")
                rows.append(f"exec\t{lbl}\t{p}\t{p}\t{e_stmt_p}\t{e_proof_p}")
                expect_refused.append((lbl, want))

            # Embedded .accord byte mismatch.
            bad_emb = tdir / "ctrl_emb_mismatch.acc"
            bad_emb.write_bytes(e_emb + b"\n")
            rows.append(f"exec\tctrl_emb_mismatch\t{e_exp_p}\t{bad_emb}\t{e_stmt_p}\t{e_proof_p}")
            expect_refused.append(("ctrl_emb_mismatch", "different ocl-bytes"))

            # Truncated pure-callee and _start proofs.
            bad_pure = tdir / "ctrl_pure_proof.proof"
            bad_pure.write_bytes(_mutate_proof_section(e_proof, "pure"))
            rows.append(f"exec\tctrl_pure_proof\t{e_exp_p}\t{e_emb_p}\t{e_stmt_p}\t{bad_pure}")
            expect_refused.append(("ctrl_pure_proof", "different "))

            bad_start = tdir / "ctrl_start_proof.proof"
            bad_start.write_bytes(_mutate_proof_section(e_proof, "start"))
            rows.append(f"exec\tctrl_start_proof\t{e_exp_p}\t{e_emb_p}\t{e_stmt_p}\t{bad_start}")
            expect_refused.append(("ctrl_start_proof", "different "))

        manifest_p = tdir / "manifest.tsv"
        manifest_p.write_text("\n".join(rows) + "\n", encoding="utf-8")
        r = subprocess.run([str(receipt_bin), str(table_p), arch, str(manifest_p)], capture_output=True, text=True)
        out_map = {}
        for ln in r.stdout.splitlines():
            if "\t" in ln:
                k, v = ln.split("\t", 1)
                out_map[k] = v

        if out_map.get("positive_exec") != "b3stdin_fast_exec matches":
            raise RuntimeError(f"positive exec receipt failed: {out_map.get('positive_exec')!r}\nstderr:\n{r.stderr}")

        refused_ok = 0
        for lbl, want_prefix in expect_refused:
            got = out_map.get(lbl, "")
            if not got.startswith(want_prefix):
                raise RuntimeError(f"control {lbl} was NOT refused as expected ({want_prefix!r}): got {got!r}")
            refused_ok += 1

        if not controls and r.returncode != 0:
            raise RuntimeError(f"receipt binary returned {r.returncode}: {r.stdout}\n{r.stderr}")

        return {
            "arch": arch,
            "contract_b32": expect_cid,
            "verdict": e_res["verdict"],
            "exec_audit": e_res,
            "controls_total": len(expect_refused),
            "controls_refused": refused_ok,
            "axioms": sorted(ALLOWED_AXIOMS),
        }


def main():
    ap = argparse.ArgumentParser(description="Carol's Lean 4 recipient receipt for standalone b3stdin-fast.")
    ap.add_argument("binary", help="Path to standalone b3stdin-fast ELF64 executable")
    ap.add_argument("--controls", action="store_true", help="Run all negative mutation controls")
    ap.add_argument("--rebuild", action="store_true", help="Force rebuild of Lean modules and native binary")
    args = ap.parse_args()
    res = run_receipt(args.binary, controls=args.controls, rebuild=args.rebuild)
    cov = res["exec_audit"].get("coverage", {})
    print(f"RECEIPT SHOWN ({res['arch']}): cid={res['contract_b32']}")
    print(
        f"  fns={cov.get('functions')} insns={cov.get('instructions')} "
        f"text={cov.get('code_bytes')}/{cov.get('text_bytes')} B"
    )
    print(f"  axioms={res['axioms']}")
    if args.controls:
        print(f"  controls_refused={res['controls_refused']}/{res['controls_total']}")


if __name__ == "__main__":
    main()
