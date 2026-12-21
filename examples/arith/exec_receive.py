#!/usr/bin/env python3
"""Carol's recipient receipt for the standalone `arith-verify` static Linux ELF64 executable.

1. Audits the standalone static ELF64 executable with both `odeverify --exec` and `ode-verify2 --exec`
   against Carol's pinned `carol_arith_verify.acc`.
2. Compiles `ArithExec.lean` (and its 14 prerequisite Lean modules), asserting standard axioms only
   (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).
3. Runs `ArithExec.lean` directly on Carol's `.acc` bytes, embedded `.accord` bytes, decoded
   statement, and embedded `.accord.proof` (no compiler, no prover, no execution of submitted machine code).
4. With `--controls`, mutates each of the 51 canonical equations, the `stdin.len` bound, stack budget,
   `needs(...)`, embedded `.accord` bytes, pure-callee proof, and `_start` proof (57 controls total),
   requiring every control to be refused.
"""
import argparse
import os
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

CONTRACT_ID = "rr2sydhldqwadx3cijlot6lgs4dy3i3l6tpw6w2y2ld5me7atypa"
CAROL_OCL = HERE / "carol_arith_verify.acc"

LEAN_MODULES = [
    "RefuteArith",
    "RefuteParse",
    "RefuteModel",
    "RefuteLines",
    "RefuteScan",
    "RefuteVerify",
    "RefuteDefs",
    "ArithStream",
    "ArithExecDefs",
    "ArithExecBridge1",
    "ArithExecBridge2",
    "ArithExecBridge3",
    "ArithExec",
]

REQUIRED_AXIOM_THEOREMS = (
    "ArithStream.refutesRange_eq_refutesBytes",
    "ArithStream.verdictLine_sound",
    "ArithExecBridge.verdict_gives",
    "ArithExec.observed",
    "ArithExec.certify",
    "ArithExec.receive",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def find_lake():
    lake = shutil.which("lake")
    if lake:
        return lake
    cand = Path.home() / ".elan" / "bin" / "lake"
    return str(cand) if cand.is_file() else None


def build_lean_modules(olean_dir):
    lake = find_lake()
    if not lake:
        raise RuntimeError("Lean `lake` not found on PATH or ~/.elan/bin/lake")
    olean_dir = Path(olean_dir)
    olean_dir.mkdir(parents=True, exist_ok=True)
    lp = subprocess.run(
        [lake, "env", "printenv", "LEAN_PATH"],
        cwd=PROOF_CORE, capture_output=True, text=True, check=True,
    ).stdout.strip()
    env = dict(os.environ, LEAN_PATH=f"{olean_dir}:{lp}")
    core_libdir = PROOF_CORE / ".lake" / "build" / "lib" / "lean"
    prev_mtime = max(
        (p.stat().st_mtime_ns for p in core_libdir.glob("*.olean")),
        default=0,
    )
    last_out = ""
    for mod in LEAN_MODULES:
        src = HERE / f"{mod}.lean"
        out = olean_dir / f"{mod}.olean"
        dep_mtime = max(src.stat().st_mtime_ns, prev_mtime)
        if not out.exists() or dep_mtime > out.stat().st_mtime_ns:
            r = subprocess.run(
                [lake, "env", "lean", "-R", str(HERE), "-o", str(out), str(src)],
                cwd=PROOF_CORE, env=env, capture_output=True, text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"Lean compile failed for {mod}.lean:\n{r.stdout}\n{r.stderr}")
            last_out = r.stdout + "\n" + r.stderr
        elif mod == "ArithExec":
            r = subprocess.run(
                [lake, "env", "lean", "-R", str(HERE), str(src)],
                cwd=PROOF_CORE, env=env, capture_output=True, text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"Lean axiom check failed for ArithExec.lean:\n{r.stdout}\n{r.stderr}")
            last_out = r.stdout + "\n" + r.stderr
        prev_mtime = max(prev_mtime, out.stat().st_mtime_ns)
    check_axioms(last_out)
    return lake, env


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


def run_manifest(lake, env, table, arch, rows, tmp_dir):
    manifest = Path(tmp_dir) / "manifest.tsv"
    manifest.write_text(
        "".join(f"{lbl}\t{ep}\t{mb}\t{sp}\t{pp}\n" for lbl, ep, mb, sp, pp in rows),
        encoding="utf-8",
    )
    r = subprocess.run(
        [lake, "env", "lean", "--run", str(HERE / "ArithExec.lean"), str(table), arch, str(manifest)],
        cwd=PROOF_CORE, env=env, capture_output=True, text=True,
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
        rf"(spec fn {re.escape(fn_name)}\([^\n]*\n(?:    decreases[^\n]*\n)?\{{\n)(.*?)(\n\}})",
        re.S,
    )
    m = pat.search(ocl_text)
    if not m:
        raise RuntimeError(f"cannot locate spec fn {fn_name} in carol_arith_verify.acc")
    lines = m.group(2).split("\n")
    last = lines[-1].strip()
    if last.startswith("[") and last.endswith("]"):
        lines[-1] = "    " + ("[0]" if fn_name == "f0" else "[0, 0]")
    else:
        lines[-1] = f"    1 + ({last})"
    return ocl_text[:m.start(2)] + "\n".join(lines) + ocl_text[m.end(2):]


def build_control_rows(carol_ocl_bytes, stmt_path, proof_path, tmp_dir):
    tmp = Path(tmp_dir)
    ocl_text = carol_ocl_bytes.decode("utf-8")
    fn_names = re.findall(r"^spec fn ([A-Za-z0-9_]+)\(", ocl_text, flags=re.M)
    assert len(fn_names) == 51, f"expected 51 spec fns, got {len(fn_names)}"

    controls = []
    # 1. All 51 canonical equation mutations
    for fn in fn_names:
        mut = mutate_spec_fn(ocl_text, fn).encode("utf-8")
        p = tmp / f"eq_{fn}.acc"
        p.write_bytes(mut)
        controls.append((f"eq:{fn}", p, p, stmt_path, proof_path, "different equations"))

    # 2. Header mutations: stdin.len, stack, needs(avx)
    for tag, old, new in (
        ("header:stdin", "requires stdin.len <= 32768", "requires stdin.len <= 32769"),
        ("header:stack", "stack(147456)", "stack(147472)"),
        ("header:needs", "stack(147456)", "stack(147456)\n    needs(avx)"),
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

    # 4. Mutated pure-callee proof (truncate first `for ` pure block)
    pf_text = Path(proof_path).read_text(encoding="utf-8")
    pf_lines = pf_text.splitlines(keepends=True)
    idx_start = next(i for i, l in enumerate(pf_lines) if l.strip() == "for _start")
    bad_pure = tmp / "bad_pure.proof"
    bad_pure.write_text("".join(pf_lines[:2] + pf_lines[idx_start:]), encoding="utf-8")
    controls.append(("proof:pure", exp_ok, exp_ok, stmt_path, bad_pure, "different"))

    # 5. Mutated `_start` proof (drop last lines of `for _start`)
    bad_exec = tmp / "bad_exec.proof"
    bad_exec.write_text("".join(pf_lines[:-2]), encoding="utf-8")
    controls.append(("proof:exec", exp_ok, exp_ok, stmt_path, bad_exec, "different"))
    return controls


def receive_executable(bin_path, *, carol_ocl=CAROL_OCL, olean_dir=None, controls=False, verifier="both"):
    carol_ocl_bytes = Path(carol_ocl).read_bytes()
    aud = ode_exec.audit_executable(str(bin_path), expect_ocl_path=str(carol_ocl), verifier=verifier)
    if aud["verdict"] != "shown":
        raise RuntimeError(f"audit_executable refused {bin_path}: {aud['errors']}")
    if aud["contract_b32"] != CONTRACT_ID:
        raise RuntimeError(f"contract ID mismatch: {aud['contract_b32']} != {CONTRACT_ID}")

    lake, env = build_lean_modules(olean_dir or (Path(tempfile.gettempdir()) / "ode_arith_exec_olean"))
    with tempfile.TemporaryDirectory(prefix="arith_exec_recv_") as tmp:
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

        rc, results, raw_out = run_manifest(lake, env, table, arch, rows, tmp)
        if results.get("main") != "arith_exec matches":
            raise RuntimeError(f"ArithExec receipt refused {bin_path} ({arch}): rc={rc} out={raw_out!r}")
        if not controls and rc != 0:
            raise RuntimeError(f"ArithExec nonzero exit {rc}: {raw_out!r}")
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
    ap = argparse.ArgumentParser(description="Verify standalone arith-verify executable with both verifiers + Lean receipt.")
    ap.add_argument("binary", help="Path to standalone static Linux ELF64 arith-verify executable")
    ap.add_argument("--contract", default=str(CAROL_OCL))
    ap.add_argument("--olean-dir", default=None)
    ap.add_argument("--controls", action="store_true", help="Run all 57 negative controls")
    ap.add_argument("--verifier", default="both", choices=("odeverify", "verify2", "both"))
    args = ap.parse_args(argv)

    res = receive_executable(
        args.binary, carol_ocl=args.contract, olean_dir=args.olean_dir,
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
