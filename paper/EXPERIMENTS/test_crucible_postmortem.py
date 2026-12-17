#!/usr/bin/env python3
"""Offline unit & causal tests for `crucible_postmortem.py` and `crucible.py` Option B postmortem & gate."""
import json
import pathlib
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import crucible
import crucible_postmortem as pm


def _make_sample_run(run_dir: pathlib.Path) -> pathlib.Path:
    """Create a minimal synthetic Crucible run directory with failures, stragglers, and native anomaly."""
    c1 = {
        "cell_id": "t1__gpt-6.2-sol__arm64__exp_prompt",
        "task": "t1", "model": "openai/gpt-6.2-sol", "target": "arm64", "arm": "exp_prompt",
        "strict_pass": False, "passing_rounds": 0, "verify2_pass": None,
        "native_status": "not_run", "native_detail": "", "total_cost_usd": 0.60,
        "total_api_s": 500.0, "total_tool_s": 30.0, "experience_loads": [],
        "rounds": [
            {"round": 1, "api_s": 250.0, "tool_s": 10.0, "cost_usd": 0.30,
             "prompt_tokens": 30000, "completion_tokens": 8000, "finish_reason": "stop",
             "category": "arith_need_entail", "stage": "pack_failed",
             "diagnostic_head": "refused in f1 (/tmp/ode_cell_x/t1.ode:42, pc +0x10):\nneed entail (arithmetic fact not shown from 91 inequalities in context)\ncannot show: 18*v51 <= 2^64 - 1"},
            {"round": 2, "api_s": 250.0, "tool_s": 20.0, "cost_usd": 0.30,
             "prompt_tokens": 42000, "completion_tokens": 32768, "finish_reason": "length",
             "category": "output_token_limit", "stage": "api_truncated", "diagnostic_head": ""},
        ],
    }
    c2 = {
        "cell_id": "t1__gpt-6.2-astra__arm64__exp_prompt",
        "task": "t1", "model": "openai/gpt-6.2-astra", "target": "arm64", "arm": "exp_prompt",
        "strict_pass": True, "passing_rounds": 1, "best_round": 2, "verify2_pass": True,
        "native_status": "fail", "native_detail": "TimeoutError: timed out",
        "total_cost_usd": 1.20, "total_api_s": 100.0, "total_tool_s": 20.0,
        "final_metrics": {"functions": 10, "instructions": 900, "code_bytes": 3600, "proof_bytes": 50000, "pack_s": 4.2, "audit_s": 0.9},
        "rounds": [
            {"round": 1, "api_s": 50.0, "tool_s": 10.0, "cost_usd": 0.60,
             "prompt_tokens": 28000, "completion_tokens": 5000, "finish_reason": "stop",
             "category": "arith_need_entail", "stage": "pack_failed",
             "diagnostic_head": "refused in f2 (/tmp/ode_cell_y/t1.ode:88, pc +0x24):\nneed entail (arithmetic fact not shown from 120 inequalities in context)\ncannot show: 18*v19 <= 2^64 - 1"},
            {"round": 2, "api_s": 50.0, "tool_s": 10.0, "cost_usd": 0.60,
             "prompt_tokens": 33000, "completion_tokens": 5100, "finish_reason": "stop",
             "category": "pass", "stage": "passed", "diagnostic_head": ""},
        ],
    }
    c3 = {
        "cell_id": "t1__gpt-6.2-sol__x86_64__exp_selfload",
        "task": "t1", "model": "openai/gpt-6.2-sol", "target": "x86_64", "arm": "exp_selfload",
        "strict_pass": False, "passing_rounds": 0, "verify2_pass": None,
        "native_status": "not_run", "native_detail": "", "total_cost_usd": 0.20,
        "total_api_s": 60.0, "total_tool_s": 10.0,
        "experience_loads": [{"file": "field_notes.md"}],
        "rounds": [
            {"round": 1, "api_s": 60.0, "tool_s": 10.0, "cost_usd": 0.20,
             "prompt_tokens": 22000, "completion_tokens": 4000, "finish_reason": "stop",
             "category": "other", "stage": "pack_failed",
             "diagnostic_head": "refused in helper (/tmp/ode_cell_z/t1.ode:12, pc +0x8):\nrefused: no rule for >>"},
        ],
    }
    c4 = {
        "cell_id": "t1__gpt-6.2-astra__x86_64__exp_selfload",
        "task": "t1", "model": "openai/gpt-6.2-astra", "target": "x86_64", "arm": "exp_selfload",
        "strict_pass": True, "passing_rounds": 1, "best_round": 1, "verify2_pass": True,
        "native_status": "pass", "native_detail": "NATIVE_PASS 10/10",
        "total_cost_usd": 0.40, "total_api_s": 70.0, "total_tool_s": 15.0,
        "final_metrics": {"functions": 8, "instructions": 700, "code_bytes": 2800, "proof_bytes": 40000, "pack_s": 3.1, "audit_s": 0.7},
        "rounds": [
            {"round": 1, "api_s": 70.0, "tool_s": 15.0, "cost_usd": 0.40,
             "prompt_tokens": 25000, "completion_tokens": 4500, "finish_reason": "stop",
             "category": "pass", "stage": "passed", "diagnostic_head": ""},
        ],
    }
    for c in (c1, c2, c3, c4):
        (run_dir / f"{c['cell_id']}.json").write_text(json.dumps(c), encoding="utf-8")
    (run_dir / "t1__gpt-6.2-sol__arm64__exp_prompt.r1.ode").write_text("fn demo() -> u64 { return 0 }\n", encoding="utf-8")
    (run_dir / "t1__gpt-6.2-sol__arm64__exp_prompt.r1.diag.txt").write_text(c1["rounds"][0]["diagnostic_head"], encoding="utf-8")
    (run_dir / "t1__gpt-6.2-astra__arm64__exp_prompt.r2.ode").write_text("fn demo() -> u64 { return 1 }\n", encoding="utf-8")
    res_p = run_dir / "results-demo.json"
    res_p.write_text(json.dumps({
        "run_id": "demo", "total_cost_usd": 2.40, "strict_passes": 2,
        "verify2_passes": 2, "native_passes": 1,
        "cells": [
            {"task": c["task"], "model": c["model"], "target": c["target"], "arm": c["arm"],
             "strict_pass": c["strict_pass"], "rounds_used": len(c["rounds"]),
             "total_cost_usd": c["total_cost_usd"], "total_api_s": c["total_api_s"], "total_tool_s": c["total_tool_s"]}
            for c in (c1, c2, c3, c4)
        ],
    }), encoding="utf-8")
    return res_p


class TestCruciblePostmortem(unittest.TestCase):
    def test_repair_pairs_distinguish_access_to_notes_from_use(self):
        def cell(arm, **fields):
            c = dict(task='words', model='m', target='arm64', arm=arm, parent_task='x25519',
                     expected_contract_id='chosen', strict_pass=False, experience_mode='self-load')
            return pathlib.Path(arm + '.json'), dict(c, **fields)

        old = cell('old')
        new = cell('new', strict_pass=True, experience_loads=[{'loaded': ['field_notes.md']}])
        inline = [cell(v, task='copy', experience_mode='prompt', strict_pass=True) for v in ('new', 'old')]
        audit = pm.extract_selfload_audit([new, old, *inline, cell('old', task='partial')])
        self.assertEqual(audit['repair_pairs'], dict(new=1, both=1, prompt=1, incomplete=1,
                         old_read=0, new_read=1, different_reads=1, **{'self-load': 1}))
        self.assertIn('new only 1', pm.format_selfload_audit_markdown(audit))
        advice = pm.extract_selfload_audit([cell('advice'), cell('facts', strict_pass=True)])
        text = pm.format_selfload_audit_markdown(advice)
        self.assertIn('facts only 1, advice only 0', text)
        self.assertIn('`x25519` 1/2', text)
        from unittest.mock import patch
        with patch.object(pm, 'format_dossier_markdown', return_value=text):
            jobs = pm.build_postmortem_jobs({'selfload_audit': advice}, allow_repro=False)
        self.assertEqual(len(jobs), 4)
        for _, _, _, prompt in jobs:
            self.assertIn('matched repair study', prompt)
            for bad in ('R4-R5', 'R1->R5', '0-pass', 'run_ode_repro'):
                self.assertNotIn(bad, prompt)
        self.assertNotIn('old only', text)
        with self.assertRaisesRegex(ValueError, 'mixed repair'):
            pm.extract_selfload_audit([old, cell('advice')])
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            pm.extract_selfload_audit([old, old])
        for field in ('experience_mode', 'parent_task', 'expected_contract_id'):
            with self.assertRaisesRegex(ValueError, field):
                pm.extract_selfload_audit([old, cell('new', **{field: 'different'})])

    def test_repair_case_can_have_its_parent_name(self):
        def cell(arm, **changes):
            record = dict(arms=['facts', 'advice'], source_b3='src', feedback_b3=arm)
            record.update(changes)
            return pathlib.Path(arm), dict(task='x25519', parent_task='x25519', model='m', target='arm64',
                                          expected_contract_id='chosen', experience_mode='prompt',
                                          arm=arm, repair=record, strict_pass=True)

        facts = cell('facts')
        pair = [facts, cell('advice')]
        self.assertEqual(pm.extract_selfload_audit(pair)['repair_pairs'], dict(both=1, prompt=1))
        for field, value in [('arms', ['old', 'new']), ('source_b3', 'other'), ('feedback_b3', 'facts'),
                             ('feedback_b3', '')]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                pm.extract_selfload_audit([facts, cell('advice', **{field: value})])
        for (_, c), label in zip(pair, ['old', 'new']):
            del c['repair']
            c['arm'] = label
        self.assertEqual(pm.extract_selfload_audit(pair)['repair_pairs'], dict(both=1, prompt=1))

    def test_brief_counts_observations_not_documents_and_finishes_the_reason(self):
        note = ('Two arrivals at the same instruction can need different comparisons. '
                'A split at the final return cannot supply either comparison. '
                'The decision keeps cases at returns.')
        items = [dict(id=k, status='proposal', proposal_path='paper/PROPOSALS/decision.md', note=note)
                 for k in ('a','b')]
        items.append(dict(id='c', status='model_limit', note='No submission arrived.'))
        with tempfile.TemporaryDirectory() as td:
            result = pathlib.Path(td)/'demo.json'
            result.write_text(json.dumps({'cells':[]}))
            brief = pm.format_empirical_brief('demo', result, disp_data={'items':items})
            self.assertIn('Items covered by a proposal (2)', brief)
            self.assertIn(note, brief)
            self.assertIn('No submission arrived.', brief)

    def test_report_retains_the_reason_for_a_deferral(self):
        note = ('Call 2 | Call 3: ' + 'context ' * 16 + '\nThe next run needs a paired control.')
        text = pm.format_dispositions_markdown({'items': [{'id': 'wait', 'status': 'deferred', 'note': note}]})
        self.assertIn(r'Call 2 \| Call 3', text)
        self.assertTrue(text.splitlines()[-1].endswith('paired control. |'))

    def test_concrete_counterexample_is_not_a_sampled_comparison(self):
        selected = dict(request='need below', search_limited=True, arithmetic={'goals':['x < 97']})
        diag = ('refused with a proof: counterexample (f, probe #1):\n'
                '  why:      return value disagrees with contract\n  input:    x=123\n'
                'Search limit reached.\n  sampled comparison at this step: x < 97')
        category = pm.run_suite.classify_failure('pack',diag,1,selected)
        self.assertEqual(category,'concrete_counterexample')
        also = diag + '\n  prover resource limit reached'
        self.assertEqual(pm.run_suite.classify_failure('pack',also,1,selected),category)
        sig = pm.normalize_diag_signature(category,diag,selected,'counterexample')
        self.assertIn('return value disagrees',sig)
        self.assertNotIn('x=123',sig)
        self.assertNotIn('search limit',sig)
        self.assertNotIn('below',sig)

    def test_same_huffman_question_at_two_proof_boundaries(self):
        question = dict(request='need below', arithmetic={'goals': ['x4(nw) > 0 or x4(nw) <= 0?']})
        def sig(phase, kind, text, cause='proof_stop'):
            return pm.normalize_diag_signature('arith_need_below', text,
                dict(question, site=dict(phase=phase, kind=kind)), cause)
        inner = sig('loop-entry', 'maintains', 'need below\nwhich case: text')
        self.assertEqual(inner, sig('loop-entry', 'maintains', 'new wording'))
        self.assertIn('x4(nw)', inner)
        self.assertNotEqual(inner, sig('loop-back-edge', 'byte', 'new wording'))
        self.assertNotEqual(inner, sig('loop-entry', 'maintains', 'new wording', 'search_limit'))

    def test_search_stop_keeps_the_request_and_charges_but_not_the_register_map(self):
        diag = ('refused in ladder (f.ode:42, pc +0x10):\n  vars: wanted=rax, expected=rdi\n'
                '  Search limit reached. This is a selected proof step.\n'
                '  need below\n  goal at this step: v42 >= 1')
        event = {'reply': 'need below'}
        probe = {'source': 'search', 'role': 'diagnostic', 'attempts': [
            {'queries': 20, 'solver_units': 55, 'elapsed_s': 0.01, 'events': [event]}]}
        output = json.dumps({'diagnostic': diag, 'selected': {'request': 'need below'},
                             'stop_cause': 'search_limit', 'search': {'f': probe}})
        record = {}
        self.assertEqual(pm.run_suite.pack_feedback(output, record), diag)
        self.assertEqual(record['selected']['request'], 'need below')
        self.assertEqual(record['stop_cause'], 'search_limit')
        stats = record['proof_search']['f']['attempts'][0]
        self.assertNotIn('events', stats)
        self.assertEqual((stats['queries'], stats['solver_units'], stats['elapsed_s']), (20, 55, 0.01))
        self.assertEqual(pm.run_suite.pack_feedback('ode: syntax error', {}), 'ode: syntax error')
        sig = pm.normalize_diag_signature('arith_need_entail', diag)
        self.assertIn('search limit', sig)
        self.assertIn('need below', sig)
        self.assertIn('>= 1', sig)
        self.assertNotIn('vars:', sig)
        self.assertNotEqual(sig, pm.normalize_diag_signature('arith_need_entail', 'need below\ncannot show: v42 >= 1'))
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td)
            _make_sample_run(p)
            cell = next(p.glob('t1__gpt-6.2-sol*.json'))
            data = json.loads(cell.read_text())
            data['rounds'][0].update(record)
            cell.write_text(json.dumps(data))
            dossier = pm.extract_postmortem_dossier(p)
            self.assertEqual(dossier['stop_causes'], {'search_limit': 1})
            self.assertIn('`search_limit`: 1', pm.format_dossier_markdown(dossier))

    def test_completed_score_requires_all_records_of_the_same_sessions(self):
        with tempfile.TemporaryDirectory() as td:
            folder=pathlib.Path(td)
            results=_make_sample_run(folder)
            score=json.loads(results.read_text())
            score.update(status='complete',total_cells=4,completed_cells=4)
            results.write_text(json.dumps(score))
            self.assertEqual(pm.extract_postmortem_dossier(folder)['n_cells'],4)
            sample=next(folder.glob('t1__*.json'))
            cell=json.loads(sample.read_text())
            for other in (dict(cell,target='different'),dict(cell,rounds=[]),{}):
                sample.write_text(json.dumps(other))
                with self.assertRaisesRegex(ValueError,'score'):
                    pm.extract_postmortem_dossier(folder)

    def test_01_dossier_clustering_meta_anomalies_and_required_dispositions(self):
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td)
            _make_sample_run(p)
            d = pm.extract_postmortem_dossier(p)
            self.assertEqual(d["n_cells"], 4)
            self.assertEqual(d["n_rounds"], 6)
            self.assertEqual(d["n_failing_rounds"], 4)
            # Both `18*v51 <= 2^64 - 1` and `18*v19 <= 2^64 - 1` MUST merge into ONE cluster of count=2
            # via bijective variable normalization (`v0`, `v1`, ...), while keeping distinct operands apart!
            merged = [cl for cl in d["failure_clusters"] if "18*v0 <= 2^64 - 1" in cl["signature"]]
            self.assertEqual(len(merged), 1)
            self.assertEqual(merged[0]["count"], 2)
            # Bijective variable check + lowered: skip
            s_diff = pm.normalize_diag_signature("arith_need_entail", "lowered: add v1, v2\ncannot show: v60 + v65 >= v68 + v91")
            s_refl = pm.normalize_diag_signature("arith_need_entail", "cannot show: v60 + v65 >= v60 + v65")
            self.assertNotIn("lowered:", s_diff)
            self.assertIn("v0 + v1 >= v2 + v3", s_diff)
            self.assertIn("v0 + v1 >= v0 + v1", s_refl)
            self.assertNotEqual(s_diff, s_refl)
            # Wall-clock elapsed time parses started_utc/finished_utc
            self.assertEqual(
                pm._wall_elapsed_s({"started_utc": "2026-12-08T06:26:25Z", "finished_utc": "2026-12-08T06:54:05Z"}),
                1660.0,
            )
            # Native anomaly detected (verify2=True, native=fail)
            self.assertEqual(len(d["native_anomalies"]), 1)
            self.assertEqual(d["native_anomalies"][0]["cell_id"], "t1__gpt-6.2-astra__arm64__exp_prompt")
            # Length truncation detected
            self.assertEqual(len(d["meta_profile"]["length_truncations"]), 1)
            # Straggler detected (530s >> 1.8 * median ~102.5s)
            disp_ids = {it["id"] for it in d["required_dispositions"]}
            self.assertTrue(any(i.startswith("straggler:t1__gpt-6.2-sol__arm64__exp_prompt") for i in disp_ids))
            self.assertTrue(any(i.startswith("native:t1__gpt-6.2-astra__arm64__exp_prompt") for i in disp_ids))
            self.assertTrue(any(i.startswith("cluster:other_") for i in disp_ids))
            md = pm.format_dossier_markdown(d)
            self.assertIn("18*v0 <= 2^64 - 1", md)
            self.assertIn("Native / Relay Anomalies", md)
            # Default sub-agent jobs all use openai/gpt-6.2-sol
            jobs = pm.build_postmortem_jobs(d)
            self.assertEqual(len(jobs), 4)
            self.assertTrue(all(j[1] == "openai/gpt-6.2-sol" for j in jobs))
            for i, (_,_,_,packet) in enumerate(jobs):
                self.assertEqual('## A. Step 5' in packet, i == 0)
                self.assertEqual('## B. Passing Cells' in packet, i == 3)
                self.assertIn('Native / Relay Anomalies', packet)
                self.assertIn('18*v0 <= 2^64 - 1', packet)
            self.assertEqual(pm.format_dossier_markdown(d),md)

    def test_review_search_skips_build_trees_before_listing_files(self):
        from unittest.mock import patch
        import os
        with tempfile.TemporaryDirectory() as td:
            root=pathlib.Path(td)
            for folder in ('lib','target','lib/.lake'):
                path=root/folder
                path.mkdir()
                (path/'note.md').write_text('test phrase')
            tools=pm.PostmortemToolset(root,root,allow_repro=False)
            seen=[]
            scan=os.scandir
            def trace(path):
                seen.append(pathlib.Path(path).name)
                return scan(path)
            with patch.object(os,'scandir',side_effect=trace):
                self.assertEqual(tools.dispatch('list_files',dict(glob_pattern='*.md')),'lib/note.md')
                self.assertEqual(tools.dispatch('grep_files',dict(pattern='phrase')),'lib/note.md:1: test phrase')
            self.assertNotIn('.lake',seen)
            self.assertNotIn('target',seen)

    def test_02_toolset_readonly_sandbox_and_credential_refusal(self):
        with tempfile.TemporaryDirectory() as td:
            repo = pathlib.Path(td) / "repo"
            rdir = pathlib.Path(td) / "run"
            repo.mkdir(); rdir.mkdir()
            (repo / "alpha.py").write_text("line1\nNEEDLE = 42\nline3\n", encoding="utf-8")
            (repo / "auth.json").write_text('{"key": "nope"}\n', encoding="utf-8")
            (rdir / "cell.r1.ode").write_text("fn f() {}\n", encoding="utf-8")
            ts = pm.PostmortemToolset(repo, rdir, allow_repro=False)
            # Valid list, read, grep
            self.assertIn("alpha.py", ts.dispatch("list_files", {"root": "repo", "glob_pattern": "*.py"}))
            self.assertNotIn("auth.json", ts.dispatch("list_files", {"root": "repo", "glob_pattern": "*"}))
            r_out = ts.dispatch("read_file", {"root": "repo", "rel_path": "alpha.py", "start_line": 2, "max_lines": 2})
            self.assertIn("2: NEEDLE = 42", r_out)
            g_out = ts.dispatch("grep_files", {"root": "repo", "pattern": "NEEDLE"})
            self.assertIn("alpha.py:2:", g_out)
            # Path traversal and credential file refused
            esc = ts.dispatch("read_file", {"root": "repo", "rel_path": "../run/cell.r1.ode"})
            self.assertIn("ERROR: path escapes", esc)
            sec = ts.dispatch("read_file", {"root": "repo", "rel_path": "auth.json"})
            self.assertIn("ERROR: refused access", sec)
            # Repro disabled cleanly reported
            rep = ts.dispatch("run_ode_repro", {"ode_rel_path": "cell.r1.ode", "target": "x86_64", "mode": "advise"})
            self.assertIn("REPRO_DISABLED", rep)

    def test_03_option_b_tool_loop_postmortem_and_report_gate(self):
        with tempfile.TemporaryDirectory() as td:
            root_d = pathlib.Path(td)
            run_dir = root_d / "run"
            out_dir = root_d / "pm_out"
            run_dir.mkdir()
            res_p = _make_sample_run(run_dir)
            seen_tools = []

            def fake_chat(model, messages, api_key, *, tools=None, tool_choice="auto", **kw):
                # Turn 1: call read_file tool; Turn 2: emit full report (> 200 chars)
                has_tool_resp = any(m.get("role") == "tool" for m in messages)
                if not has_tool_resp and tools:
                    return (
                        {
                            "role": "assistant", "content": None,
                            "tool_calls": [{
                                "id": "call_1", "type": "function",
                                "function": {
                                    "name": "read_file",
                                    "arguments": json.dumps({"root": "run_dir", "rel_path": "t1__gpt-6.2-sol__arm64__exp_prompt.r1.diag.txt"}),
                                },
                            }],
                        },
                        {"cost": 0.05, "prompt_tokens": 1000, "completion_tokens": 80},
                        0.2,
                    )
                tool_msgs = [m["content"] for m in messages if m.get("role") == "tool"]
                seen_tools.extend(tool_msgs)
                body = (
                    "## Findings\n"
                    "- HIGH: Verified `18*v51 <= 2^64 - 1` directly from `t1__gpt-6.2-sol__arm64__exp_prompt.r1.diag.txt`.\n"
                    "- Concrete fix: tighten carry bound propagation in prover with zero Meter 2 change.\n"
                    + ("Evidence verified against repo and run_dir artifacts. " * 6)
                )
                return {"role": "assistant", "content": body}, {"cost": 0.07, "prompt_tokens": 1400, "completion_tokens": 200}, 0.3

            res = pm.run_postmortem(
                run_dir, out_dir, repo_root=HERE.parent.parent, results_json=res_p,
                max_turns=4, allow_repro=False, chat_fn=fake_chat,
            )
            self.assertEqual(len(res["agents"]), 4)
            self.assertTrue(any("18*v51 <= 2^64 - 1" in t for t in seen_tools))
            self.assertAlmostEqual(res["total_cost_usd"], 0.48, places=2)
            for tag in pm.REQUIRED_SUBAGENTS:
                self.assertTrue((out_dir / f"{tag}.md").is_file())
                self.assertTrue((out_dir / f"{tag}.trace.json").is_file())
            self.assertTrue((out_dir / "POSTMORTEM-SUMMARY.md").is_file())

            # Gate MUST FAIL initially because dispositions.json items are all `open`!
            ok0, errs0, _ = pm.validate_postmortem_gate(out_dir)
            self.assertFalse(ok0)
            self.assertTrue(any("open disposition" in e for e in errs0))
            self.assertEqual(crucible.main(["postmortem", "--check-gate", str(out_dir)]), 1)
            self.assertEqual(crucible.main(["report", "demo", "--results", str(res_p), "--postmortem-dir", str(out_dir)]), 1)

            # Status `fixed` without `commit` MUST STILL FAIL!
            disp_p = out_dir / "dispositions.json"
            disp = json.loads(disp_p.read_text(encoding="utf-8"))
            for it in disp["items"]:
                it["status"] = "fixed"
                it["note"] = "resolved"
                it["commit"] = ""
            disp_p.write_text(json.dumps(disp, indent=2), encoding="utf-8")
            ok1, errs1, _ = pm.validate_postmortem_gate(out_dir)
            self.assertFalse(ok1)
            self.assertTrue(any("empty `commit`" in e for e in errs1))

            # Proposal path jail + non-empty Dual-Wirth Review outside code fences!
            prop_dir = pathlib.Path(td) / "paper" / "PROPOSALS"
            prop_dir.mkdir(parents=True, exist_ok=True)
            prop_rel = "paper/PROPOSALS/demo_prop.md"
            prop_tmp = prop_dir / "demo_prop.md"

            # (a) Absolute path outside paper/PROPOSALS/ is rejected
            for idx, it in enumerate(disp["items"]):
                if idx == 0:
                    it["status"] = "fixed"; it["commit"] = "4098ac13"; it["note"] = "fixed in prover"
                elif idx == 1:
                    it["status"] = "proposal"; it["proposal_path"] = str(prop_tmp); it["note"] = "proposed"
                else:
                    it["status"] = "deferred"; it["note"] = "External provider latency spike; evaluate compact history_mode in next preset."
            disp_p.write_text(json.dumps(disp, indent=2), encoding="utf-8")
            ok_abs, errs_abs, _ = pm.validate_postmortem_gate(out_dir, repo_root=pathlib.Path(td))
            self.assertFalse(ok_abs)
            self.assertTrue(any("repo-relative" in e for e in errs_abs), errs_abs)

            # (b) Escape path outside paper/PROPOSALS/ is rejected
            disp["items"][1]["proposal_path"] = "paper/PROPOSALS/../../escape.md"
            disp_p.write_text(json.dumps(disp, indent=2), encoding="utf-8")
            ok_esc, errs_esc, _ = pm.validate_postmortem_gate(out_dir, repo_root=pathlib.Path(td))
            self.assertFalse(ok_esc)
            self.assertTrue(any("escapes" in e for e in errs_esc), errs_esc)

            # (c) Missing proposal file under paper/PROPOSALS/ is rejected
            disp["items"][1]["proposal_path"] = prop_rel
            disp_p.write_text(json.dumps(disp, indent=2), encoding="utf-8")
            ok_miss, errs_miss, _ = pm.validate_postmortem_gate(out_dir, repo_root=pathlib.Path(td))
            self.assertFalse(ok_miss)
            self.assertTrue(any("missing proposal file" in e for e in errs_miss), errs_miss)

            # (d) Heading inside a fenced code block OR empty section is rejected
            prop_tmp.write_text("# Demo Proposal\n\n```md\n## Dual-Wirth Review\nfake\n```\n", encoding="utf-8")
            ok_fence, errs_fence, _ = pm.validate_postmortem_gate(out_dir, repo_root=pathlib.Path(td))
            self.assertFalse(ok_fence)
            self.assertTrue(any("non-empty `## Dual-Wirth Review`" in e for e in errs_fence), errs_fence)

            prop_tmp.write_text("# Demo Proposal\n\n## Dual-Wirth Review\n\n## Next\nfoo\n", encoding="utf-8")
            ok_empty, errs_empty, _ = pm.validate_postmortem_gate(out_dir, repo_root=pathlib.Path(td))
            self.assertFalse(ok_empty)
            self.assertTrue(any("non-empty `## Dual-Wirth Review`" in e for e in errs_empty), errs_empty)

            # (e) Once non-empty Dual-Wirth Review section is present under paper/PROPOSALS/ -> gate PASSES!
            prop_tmp.write_text("# Demo Proposal\n\n## Dual-Wirth Review\nDelta + Fresh agree.\n", encoding="utf-8")
            ok2, errs2, disp2 = pm.validate_postmortem_gate(out_dir, repo_root=pathlib.Path(td))
            self.assertTrue(ok2, f"gate errors: {errs2}")
            rep_md = crucible.build_report_scaffold("demo", res_p, disp_data=disp2)
            self.assertIn("Post-Mortem Disposition Gate", rep_md)
            self.assertIn("4098ac13", rep_md)

            # (f) Symlinked parent run.log must NOT bypass the read-tool path jail!
            outside_marker = pathlib.Path(td) / "outside_marker.txt"
            outside_marker.write_text("OUTSIDE_MARKER\n", encoding="utf-8")
            sub_parent = pathlib.Path(td) / "nested_exp"
            sub_run = sub_parent / "out"
            sub_run.mkdir(parents=True, exist_ok=True)
            (sub_parent / "run.log").symlink_to(outside_marker)
            env_jail = pm.PostmortemToolset(repo_root=HERE.parent.parent, run_dir=sub_run, allow_repro=False)
            got_sym = env_jail.dispatch("read_file", {"root": "run_dir", "rel_path": "run.log", "start_line": 1, "max_lines": 5})
            self.assertIn("ERROR: file not found", got_sym)
            self.assertNotIn("OUTSIDE_MARKER", got_sym)

            # Selective --only re-run updates only chosen sub-agent and preserves all 4 in POSTMORTEM-SUMMARY.md
            res_only = pm.run_postmortem(
                run_dir, out_dir, repo_root=HERE.parent.parent, results_json=res_p,
                only_tags=["pm_step7_prover_compiler"], max_turns=4, allow_repro=False, chat_fn=fake_chat,
            )
            self.assertEqual([a["tag"] for a in res_only["agents"]], ["pm_step7_prover_compiler"])
            sum_txt = (out_dir / "POSTMORTEM-SUMMARY.md").read_text(encoding="utf-8")
            for tag in pm.REQUIRED_SUBAGENTS:
                self.assertIn(tag, sum_txt)

    def test_full_diag_preferred_loaded_field_wall_elapsed_and_parity(self):
        """Dossier MUST prefer full `.diag.txt` over clipped `diagnostic_head`, unpack `loaded` lists, prefer `wall_elapsed_s`, and detect `audit_rc`/`verify2_pass` parity mismatches."""
        with tempfile.TemporaryDirectory() as td:
            run_dir = pathlib.Path(td) / "run"
            run_dir.mkdir()
            cid = "zstd_frame_decode__gpt-6.2-sol__x86_64__exp_selfload"
            (run_dir / f"{cid}.r1.diag.txt").write_text(
                "refused: definitions opened one inside another, too many deep\n", encoding="utf-8"
            )
            (run_dir / f"{cid}.json").write_text(json.dumps({
                "cell_id": cid, "task": "zstd_frame_decode", "model": "openai/gpt-6.2-sol",
                "target": "x86_64", "arm": "exp_selfload", "strict_pass": False,
                "total_cost_usd": 0.4, "total_api_s": 100.0, "total_tool_s": 5.0,
                "wall_elapsed_s": 111.25,
                "started_utc": "2026-12-09T00:00:00Z", "finished_utc": "2026-12-09T00:05:00Z",
                "experience_loads": [{"round": 1, "loaded": ["field_notes.md", "examples/der_valid__x86_64.ode"]}],
                "rounds": [
                    {
                        "round": 1, "api_s": 50.0, "tool_s": 2.0, "category": "spec_depth_limit",
                        "diagnostic_head": "refused: de",
                        "audit_rc": 0, "verify2_pass": False,
                    }
                ],
            }), encoding="utf-8")
            dossier = pm.extract_postmortem_dossier(run_dir)
            self.assertEqual(pm._wall_elapsed_s(json.loads((run_dir / f"{cid}.json").read_text(encoding="utf-8"))), 111.25)
            self.assertEqual(len(dossier["parity_mismatches"]), 1)
            sig = dossier["failure_clusters"][0]["signature"]
            self.assertIn("definitions opened one inside another", sig)
            self.assertNotEqual(sig, "refused: de")
            loads_map = dossier["meta_profile"]["by_model_task"][0]["selfload_files"]
            self.assertEqual(loads_map.get("field_notes.md"), 1)
            self.assertEqual(loads_map.get("examples/der_valid__x86_64.ode"), 1)

    def test_baseline_delta_selfload_audit_brief_and_report_gate(self):
        """Paired baseline delta, exp_selfload audit, surge dispositions, --brief, and --check-report gate."""
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            run_dir = root / "run"
            run_dir.mkdir()
            # Two matched arm pairs: x86_64 prompt passed while selfload loaded 0 files; arm64 selfload loaded x86_64 example
            (run_dir / "zfd__astra__x86_64__exp_prompt.json").write_text(json.dumps({
                "cell_id": "zfd__astra__x86_64__exp_prompt", "task": "zfd", "model": "openai/astra",
                "target": "x86_64", "arm": "exp_prompt", "strict_pass": True, "total_api_s": 40.0, "total_tool_s": 5.0,
                "rounds": [{"round": 1, "category": "passed", "stage": "passed"}],
            }), encoding="utf-8")
            (run_dir / "zfd__astra__x86_64__exp_selfload.json").write_text(json.dumps({
                "cell_id": "zfd__astra__x86_64__exp_selfload", "task": "zfd", "model": "openai/astra",
                "target": "x86_64", "arm": "exp_selfload", "strict_pass": False, "total_api_s": 30.0, "total_tool_s": 2.0,
                "experience_loads": [],
                "rounds": [{"round": 1, "category": "spec_depth_limit", "diagnostic_head": "refused: deep"}],
            }), encoding="utf-8")
            (run_dir / "zfd__sol__arm64__exp_selfload.json").write_text(json.dumps({
                "cell_id": "zfd__sol__arm64__exp_selfload", "task": "zfd", "model": "openai/sol",
                "target": "arm64", "arm": "exp_selfload", "strict_pass": False, "total_api_s": 50.0, "total_tool_s": 4.0,
                "experience_loads": [{"round": 1, "loaded": ["field_notes.md", "examples/der_valid__x86_64_2.ode"]}],
                "rounds": [{"round": 1, "category": "spec_depth_limit", "diagnostic_head": "refused: deep"}],
            }), encoding="utf-8")

            base_res = root / "results-prev.json"
            cur_res = root / "results-cur.json"
            base_res.write_text(json.dumps({
                "total_cost_usd": 10.0, "strict_passes": 2, "verify2_passes": 2, "native_passes": 2,
                "cells": [
                    {"task": "zfd", "model": "openai/astra", "target": "x86_64", "arm": "exp_prompt",
                     "strict_pass": True, "round_categories": ["unsupported_spec_or_hl", "passed"]},
                    {"task": "zfd", "model": "openai/astra", "target": "x86_64", "arm": "exp_selfload",
                     "strict_pass": True, "round_categories": ["unsupported_spec_or_hl", "passed"]},
                    {"task": "zfd", "model": "openai/sol", "target": "arm64", "arm": "exp_selfload",
                     "strict_pass": False, "round_categories": ["unsupported_spec_or_hl"] * 4},
                ],
            }), encoding="utf-8")
            cur_res.write_text(json.dumps({
                "total_cost_usd": 9.5, "strict_passes": 1, "verify2_passes": 1, "native_passes": 1,
                "cells": [
                    {"task": "zfd", "model": "openai/astra", "target": "x86_64", "arm": "exp_prompt",
                     "strict_pass": True, "round_categories": ["passed"]},
                    {"task": "zfd", "model": "openai/astra", "target": "x86_64", "arm": "exp_selfload",
                     "strict_pass": False, "round_categories": ["spec_depth_limit"] * 3},
                    {"task": "zfd", "model": "openai/sol", "target": "arm64", "arm": "exp_selfload",
                     "strict_pass": False, "round_categories": ["spec_depth_limit"] * 3},
                ],
            }), encoding="utf-8")

            dossier = pm.extract_postmortem_dossier(run_dir, results_json=cur_res, baseline_json=base_res)
            bd = dossier["baseline_delta"]
            self.assertEqual(bd["baseline_passes"], 2)
            self.assertEqual(bd["current_passes"], 1)
            self.assertEqual(len(bd["pass_to_fail"]), 1)
            deltas = {c["category"]: c["delta"] for c in bd["category_deltas"]}
            self.assertEqual(deltas["unsupported_spec_or_hl"], -6)
            self.assertEqual(deltas["spec_depth_limit"], 6)

            sa = dossier["selfload_audit"]
            self.assertEqual(sa["zero_load_where_prompt_passed"], ["zfd__astra__x86_64__exp_selfload"])
            self.assertEqual(len(sa["wrong_target_loads"]), 1)
            self.assertEqual(sa["wrong_target_loads"][0]["target"], "arm64")

            req_ids = {it["id"] for it in dossier["required_dispositions"]}
            self.assertIn("surge:spec_depth_limit", req_ids)
            self.assertIn("selfload_zero:zfd__astra__x86_64__exp_selfload", req_ids)

            brief = pm.format_empirical_brief("run-test", cur_res, baseline_json=base_res, run_dir=run_dir)
            self.assertIn("unsupported_spec_or_hl", brief)
            self.assertIn("spec_depth_limit", brief)
            self.assertIn("Zero-load where `exp_prompt` twin PASSED", brief)

            # Report validation gate: reject incomplete report, accept complete report
            bad_rep = root / "bad.md"
            bad_rep.write_text("# Report\n## Layer 1\n<fill me>\n## Layer 2\n## Layer 3\n", encoding="utf-8")
            ok_bad, errs_bad = pm.validate_report_markdown(bad_rep, results_json=cur_res, baseline_json=base_res)
            self.assertFalse(ok_bad)
            self.assertTrue(any("<fill" in e for e in errs_bad))
            self.assertTrue(any("Post-Mortem Disposition Gate" in e for e in errs_bad))
            self.assertTrue(any("unsupported_spec_or_hl" in e for e in errs_bad))

            good_rep = root / "good.md"
            good_rep.write_text(
                "# Report\n## Layer 1\nzfd astra unsupported_spec_or_hl spec_depth_limit\n"
                "## Layer 2\nClean.\n## Layer 3\nDone.\n### Post-Mortem Disposition Gate\n",
                encoding="utf-8",
            )
            ok_good, errs_good = pm.validate_report_markdown(good_rep, results_json=cur_res, baseline_json=base_res)
            self.assertTrue(ok_good, errs_good)

            # Reject bare inline text lacking markdown headings, and require --postmortem-dir in CLI
            inline_rep = root / "inline.md"
            inline_rep.write_text("Layer 1; Layer 2; Layer 3; Post-Mortem Disposition Gate\n", encoding="utf-8")
            ok_inl, errs_inl = pm.validate_report_markdown(inline_rep)
            self.assertFalse(ok_inl)
            self.assertGreaterEqual(len(errs_inl), 4)
            self.assertEqual(
                crucible.main(["report", "run-test", "--results", str(cur_res), "--check-report", str(good_rep)]),
                1,
            )

    def test_subagent_turn_cap_tool_errors_and_terse_deferred_gate(self):
        """Sub-agent loop tracks hit_turn_cap, tool_errors, penultimate-turn nudge; gate rejects terse deferred notes."""
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            repo = root / "repo"
            run_dir = root / "run"
            pm_dir = root / "pm"
            repo.mkdir(); run_dir.mkdir(); pm_dir.mkdir()
            toolset = pm.PostmortemToolset(repo, run_dir, allow_repro=False)
            seen_prompts = []
            seen_tool_names = []

            def fake_chat(model, messages, api_key, **kw):
                seen_prompts.append([m.get("content") or "" for m in messages])
                if kw.get("tools"):
                    seen_tool_names.append([(t.get("function") or {}).get("name") for t in kw["tools"]])
                    return (
                        {
                            "content": "",
                            "tool_calls": [{
                                "id": f"c{len(seen_prompts)}",
                                "function": {"name": "read_file", "arguments": json.dumps({"root": "repo", "rel_path": "missing.txt"})},
                            }],
                        },
                        {"cost": 0.01, "prompt_tokens": 20, "completion_tokens": 10},
                        0.05,
                    )
                return (
                    {"content": "FINAL REPORT " + ("x" * 220), "tool_calls": []},
                    {"cost": 0.01, "prompt_tokens": 20, "completion_tokens": 30},
                    0.05,
                )

            res = pm.run_tool_subagent(
                "pm_step45_meta_speedup", "m1", "sys", "usr", toolset, "k", max_turns=4, chat_fn=fake_chat,
            )
            self.assertTrue(res["hit_turn_cap"])
            self.assertEqual(res["max_turns"], 4)
            self.assertEqual(res["tool_errors"], 3)
            self.assertTrue(seen_tool_names and all("run_ode_repro" not in names for names in seen_tool_names))
            self.assertTrue(any("final tool-call turn before synthesis" in c for c in seen_prompts[2]))

            # Gate rejects terse deferred note (<30 chars), accepts concrete deferred note (>=30 chars)
            for tag in pm.REQUIRED_SUBAGENTS:
                (pm_dir / f"{tag}.md").write_text("x" * 240, encoding="utf-8")
            (pm_dir / "dispositions.json").write_text(json.dumps({
                "items": [{"id": "straggler:c1", "status": "deferred", "note": "later"}],
            }), encoding="utf-8")
            ok_bad, errs_bad, _ = pm.validate_postmortem_gate(pm_dir)
            self.assertFalse(ok_bad)
            self.assertTrue(any("terse note" in e for e in errs_bad))

            (pm_dir / "dispositions.json").write_text(json.dumps({
                "items": [{"id": "straggler:c1", "status": "deferred", "note": "Provider API queuing dominates 92% of wait; evaluate compact history_mode in next run."}],
            }), encoding="utf-8")
            dossier = pm_dir/'triage_dossier.json'
            for bad in (None, {}, {'required_dispositions': [None]},
                        {'required_dispositions': [{'id':'straggler:c1'}]*2}):
                if bad is not None:
                    dossier.write_text(json.dumps(bad))
                ok, errs, _ = pm.validate_postmortem_gate(pm_dir)
                self.assertFalse(ok)
                self.assertTrue(any('triage_dossier' in e for e in errs),errs)
            dossier.write_text(json.dumps({'required_dispositions': [{'id':'straggler:c1'}]}))
            ok_good, errs_good, _ = pm.validate_postmortem_gate(pm_dir)
            self.assertTrue(ok_good, errs_good)

    def test_local_disagreement_is_required_and_api_error_is_not_a_proof(self):
        with tempfile.TemporaryDirectory() as td:
            folder = pathlib.Path(td)
            for workflow in ('batch','workshop'):
                cell = dict(cell_id=workflow, task='t', model='m', target='arm64', arm=workflow+'_selfload',
                            trial=dict(workflow=workflow,experience='exp_selfload',window_s=720),
                            strict_pass=False, native_status='not_run', expected_contract_id='a'*52,
                            late_pass=False, wait_ns=720*10**9, experience_mode='self-load',actions=[],
                            rounds=[dict(stage='api_error',round=1,category='api_error',error='Prompt flagged under usage policy')])
                if workflow=='workshop':
                    cell['actions']=[dict(op='PROVE',result='stopped',stop_cause='verifier_disagreement',
                        verifiers={'odeverify':{'ok':True},'verify2':{'ok':False}})]
                (folder/(workflow+'.json')).write_text(json.dumps(cell))
            d=pm.extract_postmortem_dossier(folder)
            self.assertIn('parity:workshop_w1', {x['id'] for x in d['required_dispositions']})
            self.assertEqual(d['parity_mismatches'][0]['round'],'w1')
            self.assertIn('provider: policy',d['failure_clusters'][0]['signature'])
            triage=crucible.triage_run(folder)
            self.assertIn(('workshop','w1',True,False),triage['parity_mismatches'])
            self.assertIn('MISMATCH',crucible.format_triage_markdown(triage))
            self.assertEqual(d['meta_profile']['by_model_task'][0]['api_samples'],0)
            self.assertEqual(d['meta_profile']['by_model_task'][0]['tool_samples'],0)
            for headline in ('Search limit reached.', 'no proof found. Search limit reached.'):
                signature=pm.normalize_diag_signature('arith_need_compare',headline+'\nneed compare\ncomparison at this step: x versus y')
                self.assertIn('search limit',signature)

    def test_local_stops_and_late_calls_survive_without_a_submission(self):
        # Only two of the four model turns below reach a local tool. A
        # rejected edit, an API overrun and a submission are different events.
        with tempfile.TemporaryDirectory() as td:
            folder = pathlib.Path(td)
            for flow in ('batch','workshop'):
                cell = dict(cell_id=flow,task='t',model='m',target='arm64',arm=flow+'_selfload',
                    trial=dict(workflow=flow,experience='exp_selfload',window_s=360),strict_pass=False,
                    native_status='not_run',expected_contract_id='a'*52,late_pass=False,wait_ns=360*10**9,
                    experience_mode='self-load',actions=[],rounds=[])
                if flow=='workshop':
                    cell['actions']=[dict(op='PROVE',result='stopped',rc=1,stop_cause='proof_stop',tool_s=4),
                                     dict(op='ASM',result='stopped',rc=2,tool_s=1),
                                     dict(op='INVALID',result='rejected',reason='missing fence')]
                    cell['late_reply']=dict(request_ns=300*10**9,elapsed_ns=407*10**9,
                        finish_reason='length',api_s=107,completion_tokens=32768)
                    (folder/'workshop.w1.diag.txt').write_text('refused: no proof rule for this AND mask')
                    (folder/'workshop.w2.diag.txt').write_text('ode: /data/ode_work_a/entry.ode: no function scan')
                (folder/(flow+'.json')).write_text(json.dumps(cell))
            d=pm.extract_postmortem_dossier(folder)
            self.assertEqual((d['n_rounds'],d['n_failing_rounds'],d['n_clusters']),(0,0,0))
            stops={c['category']:c for c in d['local_clusters']}
            self.assertEqual(set(stops),{'mask_shape','entry_missing','invalid_action'})
            self.assertEqual(stops['mask_shape']['examples'][0]['diag_file'],'workshop.w1.diag.txt')
            self.assertNotIn('ode_work_',stops['entry_missing']['signature'])
            self.assertEqual(d['meta_profile']['length_truncations'][0]['round'],'late_reply')
            text=pm.format_dossier_markdown(d)
            for message in ('workshop.w1','workshop.w2','missing fence','47.000','late_reply'):
                self.assertIn(message,text)
            self.assertNotIn('workshop.rw',text)
            summary=crucible.triage_run(folder)
            self.assertEqual(summary['local_clusters'],d['local_clusters'])
            brief=crucible.format_triage_markdown(summary)
            self.assertIn('workshop.w2',brief)
            self.assertIn('47.000',brief)
            self.assertNotIn('workshop.rw',brief)

    def test_aggregate_local_stops_across_workspaces_not_search_causes(self):
        with tempfile.TemporaryDirectory() as td:
            folder=pathlib.Path(td)
            for flow in ('batch','workshop'):
                cell=dict(cell_id=flow,task='t',model='m',target='x86_64',arm=flow+'_selfload',
                    trial=dict(workflow=flow,experience='exp_selfload',window_s=360),strict_pass=False,
                    native_status='not_run',expected_contract_id='a'*52,late_pass=False,wait_ns=360*10**9,
                    experience_mode='self-load',actions=[],rounds=[])
                if flow=='workshop':
                    cell['actions']=[dict(op='ASM',rc=2,result='stopped') for _ in range(2)]
                    for n in (1,2):
                        (folder/f'workshop.w{n}.diag.txt').write_text(
                            f'ode: /data/ode_work_{n}/entry.ode: line {n}: unknown vector intrinsic `example`')
                    cell['actions'] += [dict(op='PROVE',result='stopped',stop_cause='search_limit',rc=1,
                        selected={'request':'need below'}), dict(op='PROVE',result='repeat',repeat_of='W3')]
                    (folder/'workshop.w3.diag.txt').write_text('need below')
                    cell['actions'].append(dict(op='SUBMIT',round=1,result='arith_need_below'))
                    cell['rounds']=[dict(round=1,category='arith_need_below',stop_cause='search_limit',
                        selected={'request':'need below'},diagnostic_head='need below')]
                (folder/(flow+'.json')).write_text(json.dumps(cell))
            d=pm.extract_postmortem_dossier(folder)
            self.assertEqual(d['n_failing_rounds'],1)
            self.assertEqual(d['failure_clusters'][0]['category'],'arith_need_below')
            self.assertEqual(sum(c['count'] for c in d['local_clusters']),3)
            merged,limit=d['local_clusters']
            self.assertEqual(merged['count'],2)
            self.assertEqual(limit['category'],'arith_need_below')
            item,=[x for x in d['required_dispositions'] if x['id']=='local:'+merged['cluster_id']]
            self.assertEqual(item['examples'],['workshop.w1','workshop.w2'])
            self.assertIn('sampled need below',pm.format_dossier_markdown(d))
            self.assertIn('cluster:'+d['failure_clusters'][0]['cluster_id'],
                          [x['id'] for x in d['required_dispositions']])

    def test_timed_note_audit_distinguishes_target_and_denial(self):
        cells=[]
        for flow in ('batch','workshop'):
            cell=dict(cell_id=flow,task='t',model='m',target='arm64',arm=flow+'_selfload',
                trial=dict(workflow=flow,experience='exp_selfload',window_s=360),strict_pass=False,
                native_status='not_run',expected_contract_id='a'*52,late_pass=False,wait_ns=360*10**9,
                experience_mode='self-load',actions=[],rounds=[])
            cell['experience_loads']=[dict(loaded=['note.md'],missing=['examples/x__x86_64.ode'])]
            if flow=='workshop':
                cell['experience_loads']=[dict(loaded=['examples/y__x86_64_2.ode'],missing=[])]
            cells.append((pathlib.Path(flow+'.json'),cell))
        audit=pm.extract_selfload_audit(cells)
        self.assertEqual([x['cell_id'] for x in audit['wrong_target_loads']],['workshop'])
        self.assertIn('examples/y__x86_64_2.ode',pm.format_selfload_audit_markdown(audit))

    def test_account_for_local_limits_and_resource_failures(self):
        storage = "OSError: [Errno 28] No space left on device: 'tmp.head'"
        with tempfile.TemporaryDirectory() as td:
            folder = pathlib.Path(td)
            for flow in ('workshop','batch'):
                cell = dict(cell_id=flow,task='t',model='m',target='arm64',arm=flow+'_selfload',
                    trial=dict(workflow=flow,experience='exp_selfload',window_s=720),strict_pass=False,
                    native_status='not_run',expected_contract_id='a'*52,late_pass=False,wait_ns=720*10**9,
                    experience_mode='self-load',actions=[],total_api_s=10,total_tool_s=4,wall_elapsed_s=21,
                    rounds=[dict(round=1,stage='pack_failed',category='compile_or_parse_error',
                                 api_s=1,tool_s=2,pack_queue_s=3,audit_phase_s=2,native_s=4,
                                 lean_queue_s=1.1,rust_queue_s=1.3,diagnostic_head='bad syntax')])
                if flow=='workshop':
                    cell['actions']=[dict(op='PROVE',rc=1,result='stopped'),
                        dict(op='INVALID',result='rejected',finish_reason='length',completion_tokens=32768,api_s=9)]
                    (folder/'workshop.w1.diag.txt').write_text('Traceback\n'+storage)
                else:
                    (folder/'batch.r1.diag.txt').write_text('Traceback\n'+storage)
                (folder/(flow+'.json')).write_text(json.dumps(cell))
            d=pm.extract_postmortem_dossier(folder)
            ids={x['id'] for x in d['required_dispositions']}
            self.assertTrue({'storage:workshop_w1','storage:batch_r1','length:workshop_w2'} <= ids,ids)
            self.assertEqual(d['n_failing_rounds'],2)  # no new submission
            self.assertEqual(d['meta_profile']['full_path_rounds'][0]['path_s'],12)
            self.assertEqual(d['meta_profile']['stragglers_cells'][0]['accounted_s'],21)
            md=pm.format_dossier_markdown(d)
            self.assertIn('workshop.w2',md)
            self.assertIn('workshop.w1',md)
            self.assertNotIn('workshop.rw',md)

    def test_dossier_renders_round_stragglers_and_tail_other_clusters(self):
        fake_dossier = {
            "run_dir": "/tmp/fake_run",
            "n_cells": 2, "n_rounds": 4, "n_failing_rounds": 4, "n_clusters": 2,
            "median_cell_total_s": 50.0,
            "required_dispositions": [],
            "meta_profile": {
                "by_model_task": [],
                "stragglers_cells": [],
                "stragglers_rounds": [{
                    "cell_id": "t__m__x86_64__exp", "round": 3, "api_s": 120.5, "tool_s": 3.2,
                    "prompt_tokens": 5000, "completion_tokens": 2000, "finish_reason": "stop", "category": "place_error",
                }],
                "length_truncations": [],
            },
            "native_anomalies": [],
            "passing_anomalies": [],
            "failure_clusters": [
                {
                    "cluster_id": "place_error_1", "category": "place_error", "count": 5, "final_round_count": 1,
                    "tasks": ["t"], "models": ["m"], "targets": ["x86_64"], "signature": "sig1",
                    "examples": [{"ode_file": "a.r1.ode", "cell_id": "a", "round": 1, "is_final": True}],
                },
                {
                    "cluster_id": "other_tail_9", "category": "other", "count": 1, "final_round_count": 0,
                    "tasks": ["t"], "models": ["m"], "targets": ["arm64"], "signature": "unclassified refusal",
                    "examples": [{"ode_file": "b.r2.ode", "cell_id": "b", "round": 2, "is_final": False}],
                },
            ],
        }
        md = pm.format_dossier_markdown(fake_dossier, max_clusters=1)
        self.assertIn("### Slowest Rounds", md)
        self.assertIn("`t__m__x86_64__exp.r3`: api=120.5s", md)
        self.assertIn("other_tail_9", md)

    def test_crucible15_primary_only_signature_native_outlier_and_prereg_wall(self):
        # 1. Secondary failures & NOTE lines must NOT pollute cluster signatures
        diag = (
            "NOTE: prover (search budget exceeded after 500 verifier queries).\n"
            "refused in bit_of (/tmp/x/x.ode:8, pc +0x10):\n"
            "  refused: a byte of what is no run of bytes\n"
            "also, other functions in this file also fail proof:\n"
            "  - fn `foo`: need entail — cannot show: y <= 1\n"
        )
        sig = pm.normalize_diag_signature("spec_operand_kind", diag)
        self.assertIn("a byte of what is no run of bytes", sig)
        self.assertNotIn("NOTE:", sig)
        self.assertNotIn("cannot show: y <= 1", sig)
        sig_only_note = pm.normalize_diag_signature(
            "arith_need_entail",
            "NOTE: prover (search budget exceeded after 500 verifier queries).\nrefused:\n",
        )
        self.assertEqual(sig_only_note, "arith_need_entail: <empty diagnostic>")

        # 2. Native timing outlier flagged cleanly in dossier markdown
        fake_d = {
            "run_dir": "/tmp/fake_nat",
            "n_cells": 2, "n_rounds": 2, "n_failing_rounds": 0, "n_clusters": 0,
            "median_cell_total_s": 50.0, "required_dispositions": [],
            "meta_profile": {"by_model_task": [], "stragglers_cells": [], "stragglers_rounds": [], "length_truncations": []},
            "native_anomalies": [], "failure_clusters": [],
            "passing_anomalies": [
                {"cell_id": "fast", "pass_round": 4, "ode_file": "f.ode", "functions": 10, "instructions": 500,
                 "code_bytes": 2000, "proof_bytes": 10000, "pack_s": 5.0, "audit_s": 1.0, "native_s": 15.0,
                 "native_status": "pass", "native_detail": "NATIVE_PASS"},
                {"cell_id": "slow", "pass_round": 4, "ode_file": "s.ode", "functions": 10, "instructions": 500,
                 "code_bytes": 2000, "proof_bytes": 10000, "pack_s": 5.0, "audit_s": 1.0, "native_s": 71.0,
                 "native_status": "pass", "native_detail": "NATIVE_PASS"},
            ],
        }
        md_nat = pm.format_dossier_markdown(fake_d)
        self.assertIn("native_s=71.0s [OUTLIER]", md_nat)
        self.assertNotIn("native_s=15.0s [OUTLIER]", md_nat)

        # 3. `build_prereg_markdown` shows `rounds=` and does NOT emit bogus `wall=0.0s`
        suite_p = HERE / "suites" / "crucible15-huff-x25519-zfd-c268.json"
        if suite_p.is_file():
            pre_md = crucible.build_prereg_markdown(suite_p)
            self.assertIn("rounds=`179`", pre_md)
            self.assertNotIn("wall=`0.0s`", pre_md)

    def test_crucible16_straggler_prefers_wall_elapsed(self):
        with tempfile.TemporaryDirectory() as td:
            rd = pathlib.Path(td)
            cell = {
                "task": "x25519", "model": "openai/gpt-6.2-astra", "target": "arm64", "arm": "exp_prompt",
                "started_utc": "2026-12-10T06:00:00Z", "finished_utc": "2026-12-10T06:01:40Z",
                "strict_pass": True, "verify2_pass": True, "native_status": "pass",
                "total_api_s": 90.0, "total_tool_s": 30.0, "total_cost_usd": 1.0,
                "rounds": [{"round": 1, "api_s": 90.0, "tool_s": 30.0, "stage": "passed", "category": "pass"}],
            }
            (rd / "x25519__gpt-6.2-astra__arm64__exp_prompt.json").write_text(json.dumps(cell), encoding="utf-8")
            dos = pm.extract_postmortem_dossier(rd)
            # Wall elapsed is 100.0s (not 120.0s = api + overlapped tool)
            self.assertAlmostEqual(dos["median_cell_total_s"], 100.0, places=2)

    def test_crucible17_baseline_delta_includes_active_zero_delta_categories(self):
        bd = {
            "baseline_file": "base.json", "current_file": "cur.json",
            "baseline_passes": 7, "current_passes": 7, "matched_cells": 36,
            "baseline_cost_usd": 23.53, "current_cost_usd": 24.61,
            "pass_to_fail": [], "fail_to_pass": [], "both_pass": [],
            "category_deltas": [
                {"category": "stack_budget_exceeded", "baseline": 2, "current": 2, "delta": 0},
                {"category": "zero_both", "baseline": 0, "current": 0, "delta": 0},
            ],
        }
        md = pm.format_baseline_delta_markdown(bd)
        self.assertIn("`stack_budget_exceeded` | 2 | 2 | **+0**", md)
        self.assertNotIn("`zero_both`", md)


if __name__ == "__main__":
    unittest.main()

