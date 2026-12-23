"""Stage V3 Lean 4 soundness tests for `examples/verifier/core/`.

Compiles `PathFarkasModel.lean`, `CfgModel.lean`, and `ElfCarolModel.lean` (plus
their shared `Arith256Spec`/`Arith256Math` and `ElfModel`/`Blake3Model`/`B32Model`
dependencies) against `proof-core` (`Ode.Arithmetic`) with `-DwarningAsError=true`,
audits `#print axioms` on all 13 top-level soundness theorems (standard axioms
`[propext, Classical.choice, Quot.sound]` only), checks zero
`sorry`/`axiom`/`maxHeartbeats`/`native_decide`, and runs concrete Lean 4 positive
and negative witnesses."""
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
ARITH_DIR = HERE.parent / "arith256"
GATE_DIR = HERE.parent.parent / "gate"
PROOF_CORE = ROOT / "proof-core"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_THEOREMS = [
    "PathFarkasModel.decode254_diff",
    "PathFarkasModel.rowOfGe_holds",
    "PathFarkasModel.rowsOfCmp_holds",
    "PathFarkasModel.deadBranch_unsat_of_refutes",
    "PathFarkasModel.verifiedDSubset_sound",
    "PathFarkasModel.rowsOfAff3_holds",
    "PathFarkasModel.vacuousOverwrite_sound",
    "PathFarkasModel.rowsOfCmp2_holds",
    "CfgModel.branch_dead_unreachable",
    "CfgModel.branch_trace_agree",
    "CfgModel.symStep_sound",
    "CfgModel.cfgProof_sound",
    "CfgModel.cfgProof_trace_noninterference",
    "CfgModel.loop_terminates_of_decrease",
    "CfgModel.scanVarBounds_sound",
    "CfgModel.cmpRiOffset_sound",
    "CfgModel.loopInvariant_sound",
    "ElfCarolModel.elfGateCid_sound",
    "ElfCarolModel.elfCarol_sound",
    "ElfCarolModel.bob_alice_compose_sound",
]


def _find_lake() -> str:
    env_lake = shutil.which("lake")
    if env_lake:
        return env_lake
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.exists():
        return str(elan_lake)
    raise RuntimeError("lake binary not found on PATH or ~/.elan/bin")


def _run_lean(args: list[str], lean_path: str) -> subprocess.CompletedProcess:
    lake = _find_lake()
    env = dict(os.environ)
    elan_bin = str(Path(lake).parent)
    env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = lean_path
    return subprocess.run(
        [lake, "env", "lean"] + args,
        cwd=str(PROOF_CORE),
        env=env,
        text=True,
        capture_output=True,
    )


def _ensure_proof_core_arith() -> Path:
    lib = PROOF_CORE / ".lake" / "build" / "lib" / "lean"
    arith_olean = lib / "Arithmetic.olean"
    if not arith_olean.exists():
        lake = _find_lake()
        env = dict(os.environ)
        env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")
        r = subprocess.run(
            [lake, "build", "Arithmetic"],
            cwd=str(PROOF_CORE),
            env=env,
            text=True,
            capture_output=True,
        )
        if r.returncode != 0:
            raise RuntimeError(f"lake build Arithmetic failed:\n{r.stdout}\n{r.stderr}")
    return lib


class TestCoreLeanSound(unittest.TestCase):
    def test_01_static_discipline_zero_sorry_zero_custom_axioms(self) -> None:
        forbidden = [
            (r"\bsorry\b", "sorry"),
            (r"^\s*axiom\b", "custom axiom"),
            (r"\bmaxHeartbeats\b", "maxHeartbeats"),
            (r"\bnative_decide\b", "native_decide"),
        ]
        for fname in ("PathFarkasModel.lean", "CfgModel.lean", "ElfCarolModel.lean"):
            text = (HERE / fname).read_text()
            for pat, label in forbidden:
                m = re.search(pat, text, re.MULTILINE)
                self.assertIsNone(m, f"{fname} contains forbidden {label}: {m}")

    def test_02_compile_warnings_as_errors_and_audit_all_13_axioms(self) -> None:
        pc_lib = _ensure_proof_core_arith()
        with tempfile.TemporaryDirectory(prefix="core_lean_sound_") as td:
            out_dir = Path(td)
            lean_path = str(pc_lib) + os.pathsep + str(out_dir)

            # Reuse prebuilt gate/arith .oleans in proof-core when present, else compile cleanly.
            dep_order = [
                (ARITH_DIR, ARITH_DIR / "Arith256Spec.lean", "Arith256Spec.olean"),
                (ARITH_DIR, ARITH_DIR / "Arith256Math.lean", "Arith256Math.olean"),
                (GATE_DIR, GATE_DIR / "ElfModel.lean", "ElfModel.olean"),
                (GATE_DIR, GATE_DIR / "Blake3Model.lean", "Blake3Model.olean"),
                (GATE_DIR, GATE_DIR / "B32Model.lean", "B32Model.olean"),
            ]
            for root_dir, src, olean in dep_order:
                if not (pc_lib / olean).exists():
                    r = _run_lean(
                        ["-R", str(root_dir), "-o", str(out_dir / olean), str(src)],
                        lean_path,
                    )
                    self.assertEqual(
                        r.returncode, 0,
                        f"Lean dep compile failed for {src.name}:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}",
                    )

            core_order = [
                (HERE, HERE / "PathFarkasModel.lean", "PathFarkasModel.olean"),
                (HERE, HERE / "CfgModel.lean", "CfgModel.olean"),
                (HERE, HERE / "ElfCarolModel.lean", "ElfCarolModel.olean"),
            ]
            for root_dir, src, olean in core_order:
                r = _run_lean(
                    ["-DwarningAsError=true", "-R", str(root_dir), "-o", str(out_dir / olean), str(src)],
                    lean_path,
                )
                self.assertEqual(
                    r.returncode, 0,
                    f"Lean compile failed for {src.name}:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}",
                )

            ask = out_dir / "AskAxioms.lean"
            ask.write_text(
                "import PathFarkasModel\n"
                "import CfgModel\n"
                "import ElfCarolModel\n"
                + "".join(f"#check @{thm}\n#print axioms {thm}\n" for thm in EXPECTED_THEOREMS)
                + "\n-- Positive concrete witness: cmp 1..6\n"
                "open CfgModel PathFarkasModel in\n"
                "example : condEval 1 7 7 = true ∧ condEval 2 7 8 = true ∧\n"
                "          condEval 3 3 9 = true ∧ condEval 4 9 9 = true ∧\n"
                "          condEval 5 9 3 = true ∧ condEval 6 9 9 = true := by decide\n"
                "\n-- Positive witness: Bob proves a caller calling Alice (`specFn n = n + 3`)\n"
                "-- before Alice delivers any code: r0 := 5; call Alice; r1 := 10; r0 += r1; ret (want=18)\n"
                "open CfgModel ElfCarolModel in\n"
                "example (cid : List Nat) : ∃ sym0,\n"
                "    BobProof (fun pc => match pc with\n"
                "      | 0 => some (.plain (.setConst 0 5 true))\n"
                "      | 1 => some .callCallee\n"
                "      | 2 => some (.plain (.setConst 1 10 true))\n"
                "      | 3 => some (.plain (.addWrap 0 1))\n"
                "      | 4 => some (.plain .ret)\n"
                "      | _ => none) 18 cid (fun n => n + 3) 0 sym0 := by\n"
                "  let z : Cell := ⟨0, 0, true, Nat.zero_le 1⟩\n"
                "  let sym0 : SymAbs := ⟨fun _ => z, none, [], 0⟩\n"
                "  refine ⟨sym0, ?_⟩\n"
                "  refine BobProof.stepStraight rfl (sym' := { sym0 with regs := upd sym0.regs 0 ⟨0, 5, true, Nat.zero_le 1⟩ }) rfl ?_\n"
                "  refine BobProof.stepCall rfl rfl ?_\n"
                "  let s2 := symAfterCall (fun n => n + 3) { sym0 with regs := upd sym0.regs 0 ⟨0, 5, true, Nat.zero_le 1⟩ }\n"
                "  refine BobProof.stepStraight rfl (sym' := { s2 with regs := upd s2.regs 1 ⟨0, 10, true, Nat.zero_le 1⟩ }) rfl ?_\n"
                "  refine BobProof.stepStraight rfl (sym' := { s2 with regs := upd (upd s2.regs 1 ⟨0, 10, true, Nat.zero_le 1⟩) 0 ⟨0, 18, true, Nat.zero_le 1⟩ }) rfl ?_\n"
                "  exact BobProof.retOk rfl rfl rfl rfl\n"
                "\n-- Negative witness: when fa.clean = false, clean-agreeing states can diverge at branch\n"
                "open CfgModel in\n"
                "example : ∃ (sym : SymAbs) (c1 c2 : CState) (fa : FlagAbs),\n"
                "    sym.flags = some fa ∧ fa.clean = false ∧ CleanAgree sym c1 c2 ∧\n"
                "    ∃ c1' c2', stepConcrete (.branch 1 10 20) c1 = some c1' ∧\n"
                "      stepConcrete (.branch 1 10 20) c2 = some c2' ∧ c1'.trace ≠ c2'.trace := by\n"
                "  let cell0 : Cell := ⟨0, 0, false, Nat.zero_le 1⟩\n"
                "  let fa : FlagAbs := ⟨1, 0, 0, 0, false, Nat.le_refl 1, Nat.zero_le 1⟩\n"
                "  let sym : SymAbs := ⟨fun _ => cell0, some fa, [], 1⟩\n"
                "  let c1 : CState := ⟨0, fun _ => 0, some (0, 0), []⟩\n"
                "  let c2 : CState := ⟨0, fun _ => 1, some (1, 0), []⟩\n"
                "  refine ⟨sym, c1, c2, fa, rfl, rfl, ?_, ?_⟩\n"
                "  · refine ⟨rfl, rfl, ?_, ?_⟩\n"
                "    · intro _ h; cases h\n"
                "    · intro fa' hfa hcl; injection hfa with heq; subst heq; cases hcl\n"
                "  · refine ⟨_, _, rfl, rfl, ?_⟩\n"
                "    decide\n"
            )
            r = _run_lean(["-DwarningAsError=true", str(ask)], lean_path)
            self.assertEqual(
                r.returncode, 0,
                f"Axiom & witness check failed:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}",
            )

            found: dict[str, set[str]] = {}
            for line in r.stdout.splitlines():
                m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
                if m:
                    name = m.group(1)
                    axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
                    found[name] = axs
                m0 = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
                if m0:
                    found[m0.group(1)] = set()

            for thm in EXPECTED_THEOREMS:
                self.assertIn(thm, found, f"Missing axiom report for {thm}:\n{r.stdout}")
                extra = found[thm] - ALLOWED_AXIOMS
                self.assertEqual(extra, set(), f"{thm} uses disallowed axioms: {extra}")


if __name__ == "__main__":
    unittest.main()
