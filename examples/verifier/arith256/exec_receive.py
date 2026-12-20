#!/usr/bin/env python3
"""Carol's independent Lean 4 soundness receipt for standalone `arith256-verify`.

1. Audits the standalone static Linux ELF64 executable with both `odeverify --exec`
   and `ode-verify2 --exec` against Carol's pinned `carol_arith256_verify.acc`.
2. Compiles `Arith256Exec.lean` (and its 8 local prerequisite modules) into a native
   `arith256-receipt` binary, asserting standard axioms only
   (`[propext, Classical.choice, Quot.sound]`, zero non-standard axioms).
3. Runs `arith256-receipt` directly on Carol's `.acc` bytes, embedded `.accord` bytes,
   decoded statement, and embedded `.accord.proof` (no compiler, no prover, no
   execution of submitted machine code).
4. With `--controls`, mutates each of the 64 canonical equations (`f0..f63`), the
   `stdin.len` bound, stack budget, `needs(...)`, embedded `.accord` bytes, pure-callee
   proof, and `_start` proof (70 controls total), requiring every control to be refused.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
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

CONTRACT_ID = "bbhcnwyg4dlfe4oecolale3xwwg4yjxb52lrb5rcbgcc3sp43oha"
ORDER_A_ID = "7kcksnkeezdroj32ah5qvmvz2ia5eawcdstyldbdifnganctma6q"
CAROL_OCL = HERE / "carol_arith256_verify.acc"

LEAN_MODULES = (
    "Arith256Eval",
    "Arith256Defs",
    "Arith256Spec",
    "Arith256Math",
    "Arith256Model",
    "Arith256Bridge1",
    "Arith256Bridge2",
    "Arith256Bridge3",
    "Arith256Exec",
)

REQUIRED_AXIOM_THEOREMS = (
    "Arith256Model.streamOk_sound",
    "Arith256Bridge.f0_gives",
    "Arith256Exec.observed",
    "Arith256Exec.certify",
    "Arith256Exec.receive",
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

    walk("Arith256Exec")
    return core_mods


def _local_deps(mod):
    p = HERE / f"{mod}.lean"
    return [
        dep for dep in re.findall(r"^import\s+(\w+)", p.read_text(encoding="utf-8"), flags=re.M)
        if (HERE / f"{dep}.lean").is_file()
    ]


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
    native_dir = PROOF_CORE / ".lake" / "build" / "arith256_native"
    native_dir.mkdir(parents=True, exist_ok=True)
    receipt_bin = native_dir / "arith256-receipt"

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
        elif mod == "Arith256Exec":
            r = subprocess.run(
                [lake, "env", "lean", "-R", str(HERE), str(src)],
                cwd=PROOF_CORE, capture_output=True, text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f"Lean axiom check failed for Arith256Exec.lean:\n{r.stdout}\n{r.stderr}")
            out = r.stdout + "\n" + r.stderr
        return mod, target.stat().st_mtime, did, out

    for layer in _build_layers():
        if len(layer) == 1:
            mod, mt, did, out = compile_lean_one(layer[0])
            mtimes[mod] = mt
            rebuilt = rebuilt or did
            if mod == "Arith256Exec":
                last_out = out
        else:
            with ThreadPoolExecutor(max_workers=len(layer)) as pool:
                for mod, mt, did, out in pool.map(compile_lean_one, layer):
                    mtimes[mod] = mt
                    rebuilt = rebuilt or did
                    if mod == "Arith256Exec":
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

    local_objs = []
    with ThreadPoolExecutor(max_workers=min(8, len(LEAN_MODULES))) as pool:
        for obj_p, did in pool.map(compile_c_one, LEAN_MODULES):
            local_objs.append(obj_p)
            rebuilt = rebuilt or did

    rsp_path = PROOF_CORE / ".lake" / "build" / "bin" / "odeverify.rsp"
    link_flags = [
        ln.strip().strip('"')
        for ln in rsp_path.read_text(encoding="utf-8").splitlines()
        if ln.strip() and not ln.strip().strip('"').endswith(".c.o.export")
    ]
    if force or rebuilt or not receipt_bin.exists() or receipt_bin.stat().st_mtime < core_mtime:
        r = subprocess.run(
            [lake, "env", "leanc", "-o", str(receipt_bin), *local_objs, *core_objs, *link_flags],
            cwd=PROOF_CORE, capture_output=True, text=True,
        )
        if r.returncode != 0:
            raise RuntimeError(f"leanc link failed for arith256-receipt:\n{r.stdout}\n{r.stderr}")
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
        rf"(spec fn {re.escape(fn_name)}\([^\n]*\n(?:    decreases[^\n]*\n)?\{{\n)(.*?)(\n\}})",
        re.S,
    )
    m = pat.search(ocl_text)
    if not m:
        raise RuntimeError(f"cannot locate spec fn {fn_name} in carol_arith256_verify.acc")
    repl = "    [0 for v0 in 0..1]" if fn_name == "f0" else "    0"
    assert m.group(2).strip() != repl.strip(), f"no-op mutation for {fn_name}"
    return ocl_text[:m.start(2)] + repl + ocl_text[m.end(2):]


def build_control_rows(carol_ocl_bytes, stmt_path, proof_path, tmp_dir):
    tmp = Path(tmp_dir)
    ocl_text = carol_ocl_bytes.decode("utf-8")
    fn_names = re.findall(r"^spec fn ([A-Za-z0-9_]+)\(", ocl_text, flags=re.M)
    assert len(fn_names) == 64, f"expected 64 spec fns, got {len(fn_names)}"

    controls = []
    # 1. All 64 canonical equation mutations
    for fn in fn_names:
        mut = mutate_spec_fn(ocl_text, fn).encode("utf-8")
        p = tmp / f"eq_{fn}.acc"
        p.write_bytes(mut)
        controls.append((f"eq:{fn}", p, p, stmt_path, proof_path, "different equations"))

    # 2. Header mutations: stdin.len, stack, needs(avx)
    for tag, old, new in (
        ("header:stdin", "requires stdin.len <= 1048576", "requires stdin.len <= 1048577"),
        ("header:stack", "stack(1200128)", "stack(1200144)"),
        ("header:needs", "stack(1200128)", "stack(1200128)\n    needs(avx)"),
    ):
        assert old in ocl_text, tag
        mut = ocl_text.replace(old, new, 1).encode("utf-8")
        p = tmp / f"{tag.replace(':', '_')}.acc"
        p.write_bytes(mut)
        controls.append((tag, p, p, stmt_path, proof_path, "different header"))

    # 3. Embedded `.accord` byte mismatch
    exp_p = tmp / "expected.acc"
    exp_p.write_bytes(carol_ocl_bytes)
    bad_emb = tmp / "bad_embedded.acc"
    bad_emb.write_bytes(carol_ocl_bytes + b"\n")
    controls.append(("ocl:bytes", exp_p, bad_emb, stmt_path, proof_path, "different ocl-bytes"))

    # 4. Pure-callee proof mutation and `_start` proof mutation
    pf_lines = proof_path.read_text(encoding="utf-8").splitlines(keepends=True)
    idx_start = next(i for i, ln in enumerate(pf_lines) if ln.strip() == "for _start")
    pure_mut = list(pf_lines)
    q_idx = next(i for i in range(idx_start) if pure_mut[i].startswith("q "))
    pure_mut[q_idx] = "q 0\n"
    p_pure = tmp / "bad_pure.proof"
    p_pure.write_text("".join(pure_mut), encoding="utf-8")
    controls.append(("proof:pure", exp_p, exp_p, stmt_path, p_pure, "different pure-proof"))

    start_mut = list(pf_lines)
    sq_idx = next((i for i in range(idx_start + 1, len(start_mut)) if start_mut[i].startswith("q ")), None)
    if sq_idx is not None:
        start_mut[sq_idx] = "q 0\n"
        p_start_txt = "".join(start_mut)
    else:
        p_start_txt = "".join(pf_lines[:-2])
    p_start = tmp / "bad_start.proof"
    p_start.write_text(p_start_txt, encoding="utf-8")
    controls.append(("proof:start", exp_p, exp_p, stmt_path, p_start, "different exec"))
    return controls


def receive_executable(bin_path, *, carol_ocl=CAROL_OCL, controls=False, verifier="both", force_lean=False):
    carol_ocl = Path(carol_ocl)
    carol_bytes = carol_ocl.read_bytes()
    aud = ode_exec.audit_executable(str(bin_path), expect_ocl_path=str(carol_ocl), verifier=verifier)
    if aud["verdict"] != "shown":
        raise RuntimeError(f"executable audit refused {bin_path}: {aud}")
    if aud["contract_b32"] != CONTRACT_ID:
        raise RuntimeError(f"wrong contract id {aud['contract_b32']} != {CONTRACT_ID}")

    receipt_bin = build_lean_modules(force=force_lean)

    with tempfile.TemporaryDirectory(prefix="arith256_recv_") as td:
        tmp = Path(td)
        arch, table, emb_ocl, stmt_txt, raw_pf = decode_exec_job(bin_path, carol_bytes, td)
        exp_p = tmp / "carol.acc"
        emb_p = tmp / "embedded.acc"
        stmt_p = tmp / "exec.statement"
        pf_p = tmp / "exec.proof"
        exp_p.write_bytes(carol_bytes)
        emb_p.write_bytes(emb_ocl)
        stmt_p.write_text(stmt_txt, encoding="utf-8")
        pf_p.write_bytes(raw_pf)

        rc, res, raw_out = run_manifest(
            receipt_bin, table, arch, [("ok", exp_p, emb_p, stmt_p, pf_p)], td,
        )
        if rc != 0 or res.get("ok") != "arith256_exec matches":
            raise RuntimeError(f"Lean executable receipt failed (rc={rc}):\n{raw_out}")

        ctrl_count = 0
        if controls:
            ctrls = build_control_rows(carol_bytes, stmt_p, pf_p, td)
            rows = [(lbl, ep, mb, sp, pp) for lbl, ep, mb, sp, pp, _ in ctrls]
            rc_c, res_c, raw_c = run_manifest(receipt_bin, table, arch, rows, td)
            if rc_c == 0:
                raise RuntimeError(f"controls unexpectedly returned rc=0:\n{raw_c}")
            for lbl, _, _, _, _, want_prefix in ctrls:
                got = res_c.get(lbl, "")
                if not got.startswith(want_prefix):
                    raise RuntimeError(f"control {lbl}: got {got!r}, want prefix {want_prefix!r}")
            ctrl_count = len(ctrls)

    return {
        "verdict": "shown",
        "arch": arch,
        "contract_b32": aud["contract_b32"],
        "coverage": aud["coverage"],
        "controls_refused": ctrl_count,
    }


def main():
    ap = argparse.ArgumentParser(description="Carol's Lean 4 receipt for standalone arith256-verify")
    ap.add_argument("binary", help="Path to standalone static ELF64 arith256-verify executable")
    ap.add_argument("--ocl", default=str(CAROL_OCL), help="Carol's pinned .acc file")
    ap.add_argument("--controls", action="store_true", help="Run all 70 negative mutation controls")
    ap.add_argument("--verifier", choices=("odeverify", "verify2", "both"), default="both")
    ap.add_argument("--force-lean", action="store_true", help="Force Lean/C receipt rebuild")
    args = ap.parse_args()

    out = receive_executable(
        args.binary,
        carol_ocl=args.ocl,
        controls=args.controls,
        verifier=args.verifier,
        force_lean=args.force_lean,
    )
    print(
        f"SHOWN {out['arch']} {out['contract_b32']} "
        f"fns={out['coverage']['functions']} text={out['coverage']['code_bytes']}/{out['coverage']['text_bytes']} "
        f"controls_refused={out['controls_refused']}"
    )


if __name__ == "__main__":
    main()
