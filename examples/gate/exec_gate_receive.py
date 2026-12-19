#!/usr/bin/env python3
"""Carol's recipient receipt for the standalone zero-libc `exec-gate-check` Linux ELF64 executable.

1. Audits the standalone static ELF64 executable with both `odeverify --exec` and `ode-verify2 --exec`
   against Carol's pinned `carol_exec_gate_check.acc`.
2. Compiles `ExecGateExec.lean` (and its prerequisite Lean modules), asserting standard axioms only
   (`[propext, Classical.choice, Quot.sound]`, zero extra axioms), and links the native
   `exec-gate-receipt` binary.
3. Runs `ExecGateExec` directly on Carol's `.acc` bytes, embedded `.accord` bytes, decoded
   statement, and embedded `.accord.proof` (no compiler, no prover, no execution of submitted machine code).
4. With `--controls`, mutates each of the 82 canonical equations, the `stdin.len` bound, stack budget,
   `needs(...)`, embedded `.accord` bytes, pure-callee proof, and `_start` proof (88 controls per ISA),
   requiring every control to be refused.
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

CONTRACT_ID = "76abke2ixsfdmcw3bsyt3zu6zjenrjpfofby2nh7hqkt65gzausa"
CAROL_OCL = HERE / "carol_exec_gate_check.acc"

LEAN_MODULES = (
    "GateEval",
    "B32Model",
    "B32Defs",
    "B32Bridge",
    "Blake3Model",
    "ElfModel",
    "ExecGateModel",
    "ExecGateDefs",
    "ExecGateBridge1",
    "ExecGateBridge2",
    "B3HdrDefs",
    "B3HdrModel",
    "B3HdrBridge",
    "ExecGateExec",
)

REQUIRED_AXIOM_THEOREMS = (
    "GateExecElf.execGateOut_sound",
    "GateExecElfBridge.f0_gives",
    "ExecGateExec.execGateVerdict_sound",
    "ExecGateExec.exec_gate_verdict_gives",
    "ExecGateExec.observed",
    "ExecGateExec.certify",
    "ExecGateExec.receive",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lake():
    lake = shutil.which("lake")
    if lake:
        return lake
    cand = Path.home() / ".elan" / "bin" / "lake"
    return str(cand) if cand.is_file() else None


def _collect_core_deps():
    """Walk `import` edges from `ExecGateExec.lean` and return transitive `proof-core/*.lean` module names."""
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
    walk("ExecGateExec")
    return core_mods


def build_lean_modules(*, force=False):
    """Compile `ExecGateExec.lean` (and prerequisites), verify axioms, and link native `exec-gate-receipt`."""
    lake = find_lake()
    if not lake:
        raise RuntimeError("Lean `lake` not found on PATH or ~/.elan/bin/lake")
    libdir = PROOF_CORE / ".lake" / "build" / "lib" / "lean"
    ir_dir = PROOF_CORE / ".lake" / "build" / "ir"
    native_dir = PROOF_CORE / ".lake" / "build" / "exec_gate_native"
    native_dir.mkdir(parents=True, exist_ok=True)
    receipt_bin = native_dir / "exec-gate-receipt"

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
    gate_objs = []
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
        elif mod == "ExecGateExec":
            r = subprocess.run(
                [lake, "env", "lean", "-R", str(HERE), str(src)],
                cwd=PROOF_CORE, capture_output=True, text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"Lean axiom check failed for ExecGateExec.lean:\n{r.stdout}\n{r.stderr}")
            last_out = r.stdout + "\n" + r.stderr
        if force or not o_file.exists() or o_file.stat().st_mtime < c_file.stat().st_mtime:
            r = subprocess.run(
                [lake, "env", "leanc", "-c", "-O2", "-o", str(o_file), str(c_file)],
                cwd=PROOF_CORE, capture_output=True, text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"leanc compile failed for {mod}.c:\n{r.stdout}\n{r.stderr}")
            rebuilt = True
        gate_objs.append(str(o_file))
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
            [lake, "env", "leanc", "-o", str(receipt_bin), *gate_objs, *core_objs, *link_flags],
            cwd=PROOF_CORE, capture_output=True, text=True,
        )
        if r.returncode != 0:
            raise RuntimeError(f"leanc link failed for exec-gate-receipt:\n{r.stdout}\n{r.stderr}")
    return receipt_bin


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


def decode_exec_job(bin_path, carol_ocl_bytes, tmp_dir):
    """Extract `(arch, table, embedded_ocl, stmt_text, proof_bytes)` from a static ELF64 executable."""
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


def run_manifest(receipt_bin, table, arch, rows, tmp_dir):
    manifest = Path(tmp_dir) / "manifest.tsv"
    manifest.write_text(
        "".join(f"{lbl}\t{ep}\t{mb}\t{sp}\t{pp}\n" for lbl, ep, mb, sp, pp in rows),
        encoding="utf-8",
    )
    r = subprocess.run(
        [str(receipt_bin), str(table), arch, str(manifest)],
        cwd=PROOF_CORE, capture_output=True, text=True,
    )
    results = {}
    for line in r.stdout.splitlines():
        if "\t" in line:
            lbl, msg = line.split("\t", 1)
            results[lbl] = msg
    return r.returncode, results, (r.stdout + "\n" + r.stderr).strip()


def mutate_spec_fn(ocl_text, fn_name):
    """Mutate one canonical `spec fn <fn_name>(...)` body while keeping valid `.acc` syntax."""
    pat = re.compile(
        rf"(spec fn {re.escape(fn_name)}\([^\n]*\n(?:    (?:requires|decreases)[^\n]*\n)*\{{\n)(.*?)(\n\}})",
        re.S,
    )
    m = pat.search(ocl_text)
    if not m:
        raise RuntimeError(f"cannot locate spec fn {fn_name} in carol_exec_gate_check.acc")
    lines = m.group(2).split("\n")
    last = lines[-1].strip()
    if fn_name == "b3_f0":
        mut = "    le_bytes(4, [0 for v0 in 0..8])"
    elif fn_name == "exec_gate_verdict":
        mut = "    sh_f0()"
    elif last.startswith("[") and last.endswith("]"):
        lines[-1] = "    [0, 0]"
        mut = "\n".join(lines)
    else:
        lines[-1] = f"    1 + ({last})"
        mut = "\n".join(lines)
    return ocl_text[:m.start(2)] + mut + ocl_text[m.end(2):]


def build_control_rows(carol_ocl_bytes, stmt_path, proof_path, tmp_dir):
    tmp = Path(tmp_dir)
    ocl_text = carol_ocl_bytes.decode("utf-8")
    fn_names = re.findall(r"^spec fn ([A-Za-z0-9_]+)\(", ocl_text, flags=re.M)
    assert len(fn_names) == 82, f"expected 82 spec fns, got {len(fn_names)}"

    controls = []
    # 1. All 82 canonical equation mutations
    for fn in fn_names:
        mut = mutate_spec_fn(ocl_text, fn).encode("utf-8")
        p = tmp / f"eq_{fn}.acc"
        p.write_bytes(mut)
        controls.append((f"eq:{fn}", p, p, stmt_path, proof_path, "different equations"))

    # 2. Header mutations: stdin.len, stack, needs(avx)
    for tag, old, new in (
        ("header:stdin", "requires stdin.len <= 1769472", "requires stdin.len <= 1769473"),
        ("header:stack", "stack(1785856)", "stack(1785872)"),
        ("header:needs", "stack(1785856)", "stack(1785856)\n    needs(avx)"),
    ):
        assert old in ocl_text, tag
        mut = ocl_text.replace(old, new, 1).encode("utf-8")
        p = tmp / f"{tag.replace(':', '_')}.acc"
        p.write_bytes(mut)
        controls.append((tag, p, p, stmt_path, proof_path, "different header"))

    # 3. Embedded .accord differs from Carol's expected .acc
    exp_ok = tmp / "expected.acc"
    emb_bad = tmp / "embedded_bad.acc"
    emb_bad.write_bytes(carol_ocl_bytes + b" ")
    controls.append(("ocl-bytes", exp_ok, emb_bad, stmt_path, proof_path, "different ocl-bytes"))

    # 4. Mutated pure-callee proof (truncate pure proof section before `for _start`)
    pf_text = Path(proof_path).read_text(encoding="utf-8")
    pf_lines = pf_text.splitlines(keepends=True)
    idx_start = next(i for i, l in enumerate(pf_lines) if l.strip() == "for _start")
    bad_pure = tmp / "bad_pure.proof"
    bad_pure.write_text("".join(pf_lines[:2] + pf_lines[idx_start:]), encoding="utf-8")
    controls.append(("proof:pure", exp_ok, exp_ok, stmt_path, bad_pure, "different"))

    # 5. Mutated `_start` proof (drop trailing proof lines of `for _start`)
    bad_exec = tmp / "bad_exec.proof"
    bad_exec.write_text("".join(pf_lines[:-2]), encoding="utf-8")
    controls.append(("proof:exec", exp_ok, exp_ok, stmt_path, bad_exec, "different"))
    return controls


def receive_executable(bin_path, *, carol_ocl=CAROL_OCL, controls=False, verifier="both"):
    carol_ocl_bytes = Path(carol_ocl).read_bytes()
    aud = ode_exec.audit_executable(str(bin_path), expect_ocl_path=str(carol_ocl), verifier=verifier)
    if aud["verdict"] != "shown":
        raise RuntimeError(f"audit_executable refused {bin_path}: {aud['errors']}")
    if aud["contract_b32"] != CONTRACT_ID:
        raise RuntimeError(f"contract ID mismatch: {aud['contract_b32']} != {CONTRACT_ID}")

    receipt_bin = build_lean_modules()
    with tempfile.TemporaryDirectory(prefix="exec_gate_recv_") as tmp:
        arch, table, emb_ocl, stmt_text, raw_proof = decode_exec_job(bin_path, carol_ocl_bytes, tmp)
        exp_p = Path(tmp) / "expected.acc"
        emb_p = Path(tmp) / "embedded.acc"
        stmt_p = Path(tmp) / "exec.statement"
        pf_p = Path(tmp) / "exec.proof"
        exp_p.write_bytes(carol_ocl_bytes)
        emb_p.write_bytes(emb_ocl)
        stmt_p.write_text(stmt_text, encoding="utf-8")
        pf_p.write_bytes(raw_proof)

        rows = [("main", exp_p, emb_p, stmt_p, pf_p)]
        ctrl_spec = build_control_rows(carol_ocl_bytes, stmt_p, pf_p, tmp) if controls else []
        for lbl, ep, mb, sp, pp, _ in ctrl_spec:
            rows.append((lbl, ep, mb, sp, pp))

        rc, results, raw_out = run_manifest(receipt_bin, table, arch, rows, tmp)
        if results.get("main") != "exec_gate_exec matches":
            raise RuntimeError(f"ExecGateExec receipt refused {bin_path} ({arch}): rc={rc} out={raw_out!r}")
        if not controls and rc != 0:
            raise RuntimeError(f"ExecGateExec nonzero exit {rc}: {raw_out!r}")
        n_ctrl = 0
        for lbl, _, _, _, _, want in ctrl_spec:
            got = results.get(lbl, "")
            if want not in got:
                raise RuntimeError(f"negative control `{lbl}` failed: got={got!r}, want substring {want!r}")
            n_ctrl += 1
    return {
        "arch": arch,
        "binary_b32": aud["binary_b32"],
        "contract_b32": aud["contract_b32"],
        "coverage": aud["coverage"],
        "controls_refused": n_ctrl,
    }


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Verify standalone exec-gate-check executable with both verifiers + Lean receipt."
    )
    ap.add_argument("binary", help="Path to standalone static Linux ELF64 exec-gate-check executable")
    ap.add_argument("--contract", default=str(CAROL_OCL))
    ap.add_argument("--controls", action="store_true", help="Run all 88 negative controls")
    ap.add_argument("--verifier", default="both", choices=("odeverify", "verify2", "both"))
    args = ap.parse_args(argv)

    res = receive_executable(
        args.binary, carol_ocl=args.contract,
        controls=args.controls, verifier=args.verifier,
    )
    print(
        f"RECEIVED {args.binary}: arch={res['arch']} binary={res['binary_b32']} "
        f"contract={res['contract_b32']} fns={res['coverage']['functions']} "
        f"insns={res['coverage']['instructions']} controls_refused={res['controls_refused']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
