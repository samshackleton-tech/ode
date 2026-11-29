#!/usr/bin/env python3
"""Static exhaustiveness, type-slot matrix, and benchmark-task consistency audits.

Runs in < 2 seconds at $0. Designed to catch missing AST-node dispatches, missing scalar-type
normalizations, silent allocator fallthroughs, and prompt/contract-ID drift before any paid run.
"""
import dataclasses
import inspect
import json
import os
import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lang"))
sys.path.insert(0, str(ROOT / "proof-core"))
sys.path.insert(0, str(ROOT / "paper" / "EXPERIMENTS"))

import hl_alloc
import hl_ast
import hl_inline
import ode_canon
import ode_hl
import ode_unified
import prove
import run_suite


class TestExhaustiveness(unittest.TestCase):
    def test_01_ast_stmt_exhaustiveness_across_all_walkers(self):
        """Every Stmt dataclass in `hl_ast.py` must be handled explicitly in every major AST walker."""
        stmt_names = {
            nm for nm, obj in vars(hl_ast).items()
            if isinstance(obj, type) and dataclasses.is_dataclass(obj) and nm.endswith("Stmt")
        }
        self.assertGreaterEqual(len(stmt_names), 12)

        # (label, source_text, explicitly_excluded_after_pass)
        # Note: `BlockStmt` is flattened by `_alpha_rename_blocks` before `hl_alloc` / `HLLower`.
        walkers = [
            ("hl_ast._alpha_rename_blocks", inspect.getsource(hl_ast._alpha_rename_blocks), set()),
            ("hl_ast._fold_const_lets", inspect.getsource(hl_ast._fold_const_lets), {"BufStmt", "BreakStmt", "ContinueStmt", "BlockStmt"}),
            ("hl_inline._subst_inline_stmts", inspect.getsource(hl_inline._subst_inline_stmts), set()),
            ("hl_inline._hoist_nested_calls", inspect.getsource(hl_inline._hoist_nested_calls), {"BufStmt", "BreakStmt", "ContinueStmt", "JoinStmt", "CheckStmt"}),
            ("hl_alloc._analyze_calls_and_vars", inspect.getsource(hl_alloc._analyze_calls_and_vars), {"BlockStmt"}),
            ("hl_alloc.compute_interference", inspect.getsource(hl_alloc.compute_interference), {"BlockStmt"}),
            ("ode_hl.HLLower._lower_stmt", inspect.getsource(ode_hl.HLLower._lower_stmt), {"BlockStmt"}),
        ]
        missing_report = []
        for label, src, excluded in walkers:
            need = stmt_names - excluded
            missing = sorted(nm for nm in need if not re.search(rf"\b{nm}\b", src))
            if missing:
                missing_report.append(f"{label} missing: {missing}")
        self.assertEqual(missing_report, [], "Unhandled Stmt classes:\n" + "\n".join(missing_report))

    def test_02_scalar_types_work_in_every_contract_and_inline_slot(self):
        """Every scalar integer type in `SCALAR_INT_TYPES` must lower cleanly in all 4 header slots
        (`fn` param, `fn` return, `inline fn` param, `inline fn` return) on both `x86_64` and `arm64`,
        with zero `KeyError`s or uncaught exceptions."""
        for ty in hl_ast.SCALAR_INT_TYPES:
            src = f"""\
def id_{ty}(x) {{ x }}
inline fn inl_straight_{ty}(a: {ty}) -> {ty}
    returns id_{ty}(a)
{{
    return a
}}
inline fn inl_branch_{ty}(flag: u64, a: {ty}, b: {ty}) -> {ty}
    requires flag <= 1
    returns if flag == 0 then a else b
{{
    if flag == 0 {{ return a }}
    return b
}}
fn helper_{ty}(a: {ty}) -> {ty}
    returns id_{ty}(a)
    trace depends on a
{{
    let x := inl_straight_{ty}(a)
    return x
}}
fn entry_{ty}(flag: u64, a: {ty}, b: {ty}) -> {ty}
    requires flag <= 1
    returns if flag == 0 then id_{ty}(a) else b
    trace depends on flag, a, b
    stack 128
{{
    let y := inl_branch_{ty}(flag, a, b)
    if flag == 0 {{
        return helper_{ty}(a)
    }}
    return y
}}
"""
            parsed = ode_unified.parse_unified(src, src=f"<slot_{ty}>", c_abi_fn=f"entry_{ty}")
            for arch in ("x86_64", "arm64"):
                for fn_rec in parsed["fns"]:
                    im = ode_unified._select_impl(fn_rec, arch, f"<slot_{ty}>")
                    self.assertTrue(im["lines"], f"{fn_rec['name']} on {arch} produced empty asm")

    def test_03_invalid_types_fail_cleanly_never_keyerror(self):
        """Unsupported types in `let`, `stack var`, `fn`, and `inline fn` must raise `HLErr`/`UnifiedErr`,
        never `KeyError` or silent skip."""
        bad_cases = [
            ("bad_let_ty", "fn f(x: u64) -> u64\n  returns x\n  stack 0\n{\n  let y: u32 := x\n  return y\n}\n"),
            ("bad_stack_ty", "fn f(x: u64) -> u64\n  returns x\n  stack 32\n{\n  stack var y: i64 := x\n  return y\n}\n"),
            ("bad_ret_ty", "fn f(x: u64) -> u16\n  returns x\n  stack 0\n{\n  return x\n}\n"),
            ("bad_inl_ret_ty", "inline fn g(x: u64) -> u16 { return x }\nfn f(x: u64) -> u64\n  returns x\n  stack 0\n{\n  return g(x)\n}\n"),
        ]
        for label, src in bad_cases:
            with self.subTest(case=label):
                with self.assertRaises((hl_ast.HLErr, ode_unified.UnifiedErr)):
                    p = ode_unified.parse_unified(src, src=f"<{label}>")
                    for fn_rec in p["fns"]:
                        ode_unified._select_impl(fn_rec, "x86_64", f"<{label}>")

    def test_04_prove_speculative_context_manager_restores_state(self):
        """`Prover.speculative()` must restore `furthest_root`, `hard_refusal`, and diagnostic snapshots
        on failed speculative branches and preserve updates when committed."""
        p = prove.Prover("st", [], "out", [])
        p.furthest_root = 12
        p.hard_refusal = False
        p.last, p.last_proof = "outer_err", ["a"]
        p.best_last, p.best_last_proof, p.best_last_in_spec = "outer_best", ["b"], True

        with p.speculative(restore_diag=True, fallback_last="fb", fallback_proof=["fb"]):
            p.furthest_root = 99
            p.hard_refusal = True
            p.last, p.last_proof = "inner_err", ["c"]
            p.best_last, p.best_last_proof, p.best_last_in_spec = "inner_best", ["d"], False

        self.assertEqual(p.furthest_root, 12)
        self.assertFalse(p.hard_refusal)
        self.assertEqual(p.last, "outer_err")
        self.assertEqual(p.best_last, "outer_best")
        self.assertTrue(p.best_last_in_spec)

        with p.speculative() as ok:
            p.furthest_root = 42
            ok[0] = True
        self.assertEqual(p.furthest_root, 42)

    def test_05_all_benchmark_task_jsons_and_prompts_consistent(self):
        """Every benchmark task JSON must agree with its reference solution's canonical contract ID
        on both `x86_64` and `arm64`, and any target-specific `needs`/`requires` header must be
        explicitly mandated in `build_initial_user_prompt`."""
        tasks_dir = ROOT / "paper" / "EXPERIMENTS" / "tasks"
        stores = (str(tasks_dir), str(ROOT / "proof-core" / "examples" / "ebpf"), str(ROOT / "std"))
        task_paths = sorted(tasks_dir.glob("*.json"))
        self.assertGreaterEqual(len(task_paths), 9)

        for tp in task_paths:
            task = json.loads(tp.read_text(encoding="utf-8"))
            ref_path = ROOT / task["reference_solution"]
            self.assertTrue(ref_path.exists(), f"{tp.name}: missing reference_solution {ref_path}")
            ref_text = ref_path.read_text(encoding="utf-8")
            entry = task["entry_fn"]
            parsed = ode_unified.parse_unified(ref_text, str(ref_path), c_abi_fn=entry, stores=stores)

            for tgt in ("x86_64", "arm64"):
                exp_cid = run_suite.expected_contract_id_for(task, tgt)
                if not exp_cid:
                    continue
                # Extract target spec & verify canonical contract ID matches `expected_contract_id_for`
                fn_rec = parsed["fns_by_name"][entry]
                impl = ode_unified._select_impl(fn_rec, tgt, str(ref_path))
                if impl is None:
                    continue
                sp_txt, _ = ode_unified.extract_spec(parsed, target_key=tgt, src=str(ref_path))
                got_cid = ode_canon.canonicalize(sp_txt, entry)["contract_id"]
                self.assertEqual(
                    got_cid, exp_cid,
                    f"{tp.name} ({tgt}): reference contract_id {got_cid} != task JSON expected {exp_cid}",
                )
                # Verify prompt explicitly requires target block header whenever it carries target clauses
                blk_hdr = (task.get("target_block_header") or {}).get(tgt, "")
                if re.search(r"\b(?:needs|requires|stack)\b", blk_hdr):
                    prompt = run_suite.build_initial_user_prompt(task, tgt)
                    self.assertIn("MUST wrap", prompt, f"{tp.name} ({tgt}): prompt must mandate `{blk_hdr}`")
                    self.assertIn(blk_hdr, prompt, f"{tp.name} ({tgt}): prompt missing `{blk_hdr}`")


if __name__ == "__main__":
    unittest.main()
