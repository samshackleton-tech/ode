#!/usr/bin/env python3
"""Tests for advice/estimate.py: static bounds, concrete memory traces, all five Layer-1
hazard classes (positive and negative controls), L1D LRU simulation, variant comparison,
and budget enforcement. Runs offline under CPython and PyPy without Lean."""
import os, sys, tempfile, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
for d in (HERE, os.path.join(ROOT, "lang"), os.path.join(ROOT, "arm64"), os.path.join(ROOT, "core")):
    if d not in sys.path:
        sys.path.insert(0, d)
import estimate, odec


def _compile_and_decode(src_text, fn_names):
    with tempfile.TemporaryDirectory() as d:
        src_path = os.path.join(d, "prog.ode")
        with open(src_path, "w") as f:
            f.write(src_text)
        target, _, _, _ = odec.source(src_text, src_path)
        progs, lmaps, frames = {}, {}, {}
        for name in fn_names:
            info = odec.compile_info(src_path, name)
            sym = info["symbol"]
            obj_path = os.path.join(d, f"{sym}.o")
            with open(obj_path, "wb") as f:
                f.write(info["elf"])
            _, dec = estimate.decode_object(obj_path, sym, target)
            progs[sym] = dec
            lmaps[sym] = info["line_map"]
            frames[sym] = info["frame"]
        return target, progs, lmaps, frames


class StaticTests(unittest.TestCase):
    def test_arm_mix_apple_vs_ampere_icache_lines(self):
        src = os.path.join(ROOT, "proof-core", "examples", "arm64", "mix.ode")
        info = odec.compile_info(src, "mix16_6")
        with tempfile.TemporaryDirectory() as d:
            op = os.path.join(d, "mix.o")
            with open(op, "wb") as f:
                f.write(info["elf"])
            _, dec = estimate.decode_object(op, "arm_mix16_6", "arm64")
        rep_apple = estimate.static_analyze(dec, "arm64", "apple_m", info["line_map"], info["frame"])
        rep_amp = estimate.static_analyze(dec, "arm64", "ampere1", info["line_map"], info["frame"])
        self.assertEqual(rep_apple["whole"]["instructions"], 26)
        self.assertEqual(rep_apple["code_bytes"], 104)
        self.assertEqual(rep_apple["frame_bytes"], 96)
        # 104 bytes fits in 1 Apple M 128 B cache line, but needs 2 AmpereOne 64 B cache lines
        self.assertEqual(rep_apple["icache_lines"], 1)
        self.assertEqual(rep_amp["icache_lines"], 2)
        self.assertGreater(rep_apple["whole"]["compute_lower_bound"], 0)
        self.assertGreater(rep_amp["whole"]["compute_lower_bound"], 0)

    def test_zen4_double_pumps_512bit_over_zen5(self):
        src = os.path.join(ROOT, "wide", "p16.ode")
        info = odec.compile_info(src, "p16")
        with tempfile.TemporaryDirectory() as d:
            op = os.path.join(d, "p16.o")
            with open(op, "wb") as f:
                f.write(info["elf"])
            _, dec = estimate.decode_object(op, info["symbol"], "x86_64")
        rep_z5 = estimate.static_analyze(dec, "x86_64", "zen5", info["line_map"], info["frame"])
        rep_z4 = estimate.static_analyze(dec, "x86_64", "zen4", info["line_map"], info["frame"])
        rep_ice = estimate.static_analyze(dec, "x86_64", "icelake", info["line_map"], info["frame"])
        # Zen 4 double-pumps 512-bit AVX-512 execution, so its vector throughput and compute bound exceed Zen 5's
        self.assertGreater(rep_z4["whole"]["unit_throughput"]["vec"], rep_z5["whole"]["unit_throughput"]["vec"])
        self.assertGreater(rep_z4["whole"]["compute_lower_bound"], rep_z5["whole"]["compute_lower_bound"])
        self.assertGreater(rep_ice["whole"]["compute_lower_bound"], 0)
        self.assertGreaterEqual(len(rep_z5["loops"]), 1)

    def test_adler32_loop_alignment_advice(self):
        src = os.path.join(ROOT, "kcheck", "programs", "adler32", "adler32.ode")
        info = odec.compile_info(src, "adler32")
        with tempfile.TemporaryDirectory() as d:
            op = os.path.join(d, "adler.o")
            with open(op, "wb") as f:
                f.write(info["elf"])
            _, dec = estimate.decode_object(op, info["symbol"], "x86_64")
        rep = estimate.static_analyze(dec, "x86_64", "zen5", info["line_map"], info["frame"])
        self.assertEqual(len(rep["loops"]), 1)
        lp = rep["loops"][0]
        # 108 bytes crossing 3 lines when misaligned -> aligning saves 1 i-cache line
        self.assertEqual(lp["icache_lines"], 3)
        self.assertEqual(lp["min_icache_lines"], 2)
        self.assertTrue(lp["align_saves_line"])


class HazardTests(unittest.TestCase):
    def test_line_split_and_page_crossing_arm64_sizes(self):
        # One 16-byte NEON load from [x1] and store to [x0]
        src = """target arm64
fn copy16 as "t_copy16" {
  ld1 {v0.4s}, [x1]
  st1 {v0.4s}, [x0]
  ret
}
"""
        target, progs, lmaps, frames = _compile_and_decode(src, ["copy16"])
        # 1. Aligned: 0 splits, 0 page crossings on both AmpereOne (64 B / 4 KiB) and Apple M (128 B / 16 KiB)
        tr0 = estimate.trace_memory(progs, "t_copy16", target,
                                    init_regs={"x0": 0x100000, "x1": 0x200400}, line_maps=lmaps)
        self.assertTrue(tr0["returned"])
        m_amp0 = estimate.analyze_memory(tr0, target, "ampere1")
        m_app0 = estimate.analyze_memory(tr0, target, "apple_m")
        self.assertEqual(m_amp0["line_splits"], 0)
        self.assertEqual(m_app0["line_splits"], 0)
        self.assertEqual(m_amp0["page_crossings"], 0)
        self.assertEqual(m_app0["page_crossings"], 0)

        # 2. Offset +60: crosses 64 B cache line (AmpereOne split!) but stays inside 128 B Apple M cache line!
        tr60 = estimate.trace_memory(progs, "t_copy16", target,
                                     init_regs={"x0": 0x100000, "x1": 0x200400 + 60}, line_maps=lmaps)
        m_amp60 = estimate.analyze_memory(tr60, target, "ampere1")
        m_app60 = estimate.analyze_memory(tr60, target, "apple_m")
        self.assertEqual(m_amp60["line_splits"], 1)
        self.assertEqual(m_app60["line_splits"], 0)

        # 3. Offset +4092: crosses 4 KiB page (AmpereOne page crossing!) but NOT 16 KiB Apple M page!
        tr4k = estimate.trace_memory(progs, "t_copy16", target,
                                     init_regs={"x0": 0x100000, "x1": 0x200000 + 4092}, line_maps=lmaps)
        m_amp4k = estimate.analyze_memory(tr4k, target, "ampere1")
        m_app4k = estimate.analyze_memory(tr4k, target, "apple_m")
        self.assertEqual(m_amp4k["page_crossings"], 1)
        self.assertEqual(m_amp4k["line_splits"], 1)
        self.assertEqual(m_app4k["page_crossings"], 0)
        self.assertEqual(m_app4k["line_splits"], 1)

        # 4. Offset +16380: crosses 16 KiB page on Apple M too!
        tr16k = estimate.trace_memory(progs, "t_copy16", target,
                                      init_regs={"x0": 0x100000, "x1": 0x200000 + 16380}, line_maps=lmaps)
        m_app16k = estimate.analyze_memory(tr16k, target, "apple_m")
        self.assertEqual(m_app16k["page_crossings"], 1)

    def test_stlf_clean_vs_partial_arm64(self):
        # Clean STLF: store 8 B to [sp], load 8 B from [sp]
        src_clean = """target arm64
fn clean as "t_clean" {
  sub sp, sp, 16
  str x0, [sp, 0]
  ldr x1, [sp, 0]
  add sp, sp, 16
  ret
}
"""
        # Partial STLF: two 8 B stores to [sp, 0] and [sp, 8], then one 16 B vector load from [sp]
        src_partial = """target arm64
fn partial as "t_partial" {
  sub sp, sp, 16
  str x0, [sp, 0]
  str x1, [sp, 8]
  add x2, sp, 0
  ld1 {v0.4s}, [x2]
  add sp, sp, 16
  ret
}
"""
        t1, p1, lm1, _ = _compile_and_decode(src_clean, ["clean"])
        mc = estimate.analyze_memory(estimate.trace_memory(p1, "t_clean", t1, line_maps=lm1), t1, "apple_m")
        self.assertEqual(mc["stlf_clean"], 1)
        self.assertEqual(mc["stlf_partial"], 0)

        t2, p2, lm2, _ = _compile_and_decode(src_partial, ["partial"])
        mp = estimate.analyze_memory(estimate.trace_memory(p2, "t_partial", t2, line_maps=lm2), t2, "apple_m")
        self.assertEqual(mp["stlf_partial"], 1)
        self.assertEqual(mp["details"]["stlf_partial"][0]["load_line"], 7)
        self.assertGreater(mp["hazard_cycles"], 0)

    def test_4k_aliasing_positive_and_negative_x86(self):
        # Store 8 B to [rdi], then immediately load 8 B from [rsi]
        src = """target x86_64
fn st_ld as "t_st_ld" {
  mov qword ptr [rdi], rdx
  mov rax, qword ptr [rsi]
  ret
}
"""
        target, progs, lmaps, _ = _compile_and_decode(src, ["st_ld"])
        # Positive: rdi and rsi share low 12 bits (0x100000 and 0x200000) -> 4K alias on Zen 5 and Ice Lake!
        tr_hit = estimate.trace_memory(progs, "t_st_ld", target,
                                       init_regs={"rdi": 0x100000, "rsi": 0x200000, "rdx": 7}, line_maps=lmaps)
        mz_hit = estimate.analyze_memory(tr_hit, target, "zen5")
        mi_hit = estimate.analyze_memory(tr_hit, target, "icelake")
        self.assertEqual(mz_hit["alias_4k"], 1)
        self.assertEqual(mi_hit["alias_4k"], 1)
        self.assertGreater(mz_hit["hazard_cycles"], 0)

        # Negative: rdi=0x100000, rsi=0x200400 -> different low 12 bits -> 0 aliases!
        tr_ok = estimate.trace_memory(progs, "t_st_ld", target,
                                      init_regs={"rdi": 0x100000, "rsi": 0x200400, "rdx": 7}, line_maps=lmaps)
        mz_ok = estimate.analyze_memory(tr_ok, target, "zen5")
        self.assertEqual(mz_ok["alias_4k"], 0)
        self.assertEqual(mz_ok["hazard_cycles"], 0)

    def test_l1d_set_conflict_detection(self):
        # Zen 5 L1D: 48 KiB, 12 ways, 64 B lines -> 64 sets -> stride 4096 B maps every access to set 0!
        def make_trace(n_lines):
            # Access n_lines twice so warm-cache simulation measures conflict evictions
            accs = []
            for pass_i in range(2):
                for j in range(n_lines):
                    accs.append({
                        "step": pass_i * n_lines + j, "fn": "f", "pc": 0, "kind": "R",
                        "addr": 0x100000 + j * 4096, "size": 8, "file": "f.ode", "line": 1, "typed": "mov",
                    })
            return {"steps": len(accs), "returned": True, "fault": None, "accesses": accs,
                    "dyn_ops": [], "final_regs": {}, "sp_entry": 0x70000000}

        # 8 lines in set 0 fits inside 12 ways -> no conflict, 0 warm misses
        m_fit = estimate.analyze_memory(make_trace(8), "x86_64", "zen5")
        self.assertFalse(m_fit["l1d_set_conflict"])
        self.assertEqual(m_fit["l1d_max_set_depth"], 8)
        self.assertEqual(m_fit["l1d_warm_misses"], 0)
        self.assertEqual(m_fit["l1d_cold_misses"], 8)

        # 14 lines in set 0 exceeds 12 ways -> set conflict + warm misses!
        m_ov = estimate.analyze_memory(make_trace(14), "x86_64", "zen5")
        self.assertTrue(m_ov["l1d_set_conflict"])
        self.assertEqual(m_ov["l1d_max_set_depth"], 14)
        self.assertGreater(m_ov["l1d_warm_misses"], 0)

    def test_trace_across_arm64_calls_and_compare_and_budgets(self):
        src = os.path.join(ROOT, "proof-core", "examples", "arm64", "mix.ode")
        progs, lmaps, frames = {}, {}, {}
        with tempfile.TemporaryDirectory() as d:
            for name in ("mix16_3", "mix16_again", "mix16_6"):
                info = odec.compile_info(src, name)
                sym = info["symbol"]
                op = os.path.join(d, f"{sym}.o")
                with open(op, "wb") as f:
                    f.write(info["elf"])
                _, dec = estimate.decode_object(op, sym, "arm64")
                progs[sym] = dec
                lmaps[sym] = info["line_map"]
                frames[sym] = info["frame"]
        st = estimate.static_analyze(progs["arm_mix16_6"], "arm64", "ampere1", lmaps["arm_mix16_6"], frames["arm_mix16_6"])
        tr_good = estimate.trace_memory(progs, "arm_mix16_6", "arm64",
                                        init_regs={"x0": 0x100000, "x1": 0x110400, "x2": 0x120800}, line_maps=lmaps)
        tr_bad = estimate.trace_memory(progs, "arm_mix16_6", "arm64",
                                       init_regs={"x0": 0x100007, "x1": 0x110407, "x2": 0x120807}, line_maps=lmaps)
        mg = estimate.analyze_memory(tr_good, "arm64", "ampere1", frames["arm_mix16_6"])
        mb = estimate.analyze_memory(tr_bad, "arm64", "ampere1", frames["arm_mix16_6"])
        self.assertTrue(mg["returned"])
        self.assertEqual(mg["steps"], 118)
        self.assertEqual(mg["line_splits"], 0)
        self.assertEqual(mb["line_splits"], 4)
        self.assertGreater(mb["est_warm_cycles"], mg["est_warm_cycles"])

        cmp_text = estimate.compare_reports("aligned", st, mg, "unaligned", st, mb)
        self.assertIn("cache-line splits", cmp_text)
        self.assertIn("est warm-L1 total (cyc)", cmp_text)

        self.assertEqual(estimate.check_budgets(st, mg, {"max_bytes": 128, "max_line_splits": 0}), [])
        errs = estimate.check_budgets(st, mb, {"max_bytes": 64, "max_line_splits": 0})
        self.assertEqual(len(errs), 2)
        self.assertTrue(any("max_bytes" in e for e in errs))
        self.assertTrue(any("max_line_splits" in e for e in errs))

    def test_calibrate_predictions_offline(self):
        import calibrate
        with tempfile.TemporaryDirectory() as d:
            _, pairs_x86 = calibrate.predict_x86("zen5", d)
            _, pairs_arm = calibrate.predict_arm64("ampere1", d)
        by_x = {p["name"]: p for p in pairs_x86}
        self.assertGreater(by_x["p16_align"]["pred_b_warm"], by_x["p16_align"]["pred_a_warm"])
        self.assertGreater(by_x["alias_4k"]["pred_b_warm"], by_x["alias_4k"]["pred_a_warm"])
        self.assertGreater(by_x["stlf_width"]["pred_b_warm"], by_x["stlf_width"]["pred_a_warm"])
        self.assertGreater(by_x["l1d_set_conflict"]["pred_b_warm"], by_x["l1d_set_conflict"]["pred_a_warm"])
        by_a = {p["name"]: p for p in pairs_arm}
        self.assertGreater(by_a["arm_mix_align"]["pred_b_warm"], by_a["arm_mix_align"]["pred_a_warm"])
        self.assertGreater(by_a["arm_stlf_width"]["pred_b_warm"], by_a["arm_stlf_width"]["pred_a_warm"])
        self.assertGreater(by_a["arm_l1d_conflict"]["pred_b_warm"], by_a["arm_l1d_conflict"]["pred_a_warm"])

    def test_cfg_no_cross_ret_dependency_and_no_early_ret_penalty(self):
        # 1. Mutually exclusive early-returning blocks writing the same register x4 must NOT
        # chain their critical paths across `ret` instructions (bug found on der_tlv_len_arm64).
        src_split = """target arm64
fn two_arms as "t_two_arms" {
  cmp x0, 1
  b.eq @arm1
  add x4, x1, 1
  add x4, x4, 2
  add x4, x4, 3
  mov x0, x4
  ret
@arm1:
  add x4, x1, 4
  add x4, x4, 5
  add x4, x4, 6
  mov x0, x4
  ret
}
"""
        t, progs, lmaps, frames = _compile_and_decode(src_split, ["two_arms"])
        rep = estimate.static_analyze(progs["t_two_arms"], t, "apple_m", lmaps["t_two_arms"], frames["t_two_arms"])
        self.assertIsNotNone(rep["paths"])
        self.assertEqual(rep["paths"]["count"], 2)
        # Each arm has 3 dependent adds (crit = 3.0), NEVER 6.0 chained across `ret`!
        self.assertLessEqual(rep["whole"]["critical_path"], 4.0)

        # 2. Removing early `ret` instructions so execution falls through every branch must NOT
        # improve expected path cost (bug found on base64_char_val_arm64).
        src_early = """target arm64
fn early as "t_early" {
  cmp x0, 1
  if eq {
    mov x0, 10
    ret
  }
  cmp x0, 2
  if eq {
    mov x0, 20
    ret
  }
  cmp x0, 3
  if eq {
    mov x0, 30
    ret
  }
  mov x0, 99
  ret
}
"""
        src_fall = """target arm64
fn fall as "t_fall" {
  mov x1, x0
  mov x0, 99
  cmp x1, 1
  if eq {
    mov x0, 10
  }
  cmp x1, 2
  if eq {
    mov x0, 20
  }
  cmp x1, 3
  if eq {
    mov x0, 30
  }
  ret
}
"""
        t1, p1, lm1, f1 = _compile_and_decode(src_early, ["early"])
        t2, p2, lm2, f2 = _compile_and_decode(src_fall, ["fall"])
        r_early = estimate.static_analyze(p1["t_early"], t1, "apple_m", lm1["t_early"], f1["t_early"])
        r_fall = estimate.static_analyze(p2["t_fall"], t2, "apple_m", lm2["t_fall"], f2["t_fall"])
        self.assertLess(r_early["paths"]["expected_lower_bound"], r_fall["paths"]["expected_lower_bound"])
        self.assertLessEqual(r_early["whole"]["compute_lower_bound"], r_fall["whole"]["compute_lower_bound"])

    def test_09_uica_pipeline_simulator_calibrated_against_hardware(self):
        """uiCA-style pipeline simulator models macro-op fusion, move elimination, and out-of-order
        port scheduling, matching >=75% of bare-metal PMU kernels within 10% on Zen 5 and Ice Lake."""
        import json, statistics
        import pmu_validate, uica_sim
        kernels = (
            list(pmu_validate.TARGETED_KERNELS)
            + list(pmu_validate.AVX512_KERNELS)
            + pmu_validate.generate_random_kernels(True)
        )
        with tempfile.TemporaryDirectory() as td:
            seqs = {}
            for name, _, src in kernels:
                p = os.path.join(td, f"{name}.ode")
                with open(p, "w", encoding="utf-8") as f:
                    f.write(src)
                info = odec.compile_info(p, name)
                obj_p = os.path.join(td, f"{name}.o")
                with open(obj_p, "wb") as f:
                    f.write(info["elf"])
                _, seqs[name] = pmu_validate.extract_loop_seq(obj_p, info["symbol"])

            for fname, arch, min_w10 in (
                ("pmu-zen5-epyc9255.json", "zen5", 19),
                ("pmu-zen4.json", "zen4", 20),
                ("pmu-icelake.json", "icelake", 19),
            ):
                with open(os.path.join(HERE, "results", fname), "r", encoding="utf-8") as f:
                    data = json.load(f)
                errs = []
                for rec in data["records"]:
                    sim = uica_sim.simulate_loop(seqs[rec["name"]], arch, iterations=16)
                    errs.append(abs(100.0 * (sim["cycles_per_iter"] - rec["measured"]) / rec["measured"]))
                w10 = sum(1 for e in errs if e <= 10.0)
                self.assertGreaterEqual(w10, min_w10, f"{fname}: only {w10}/25 within 10%")
                self.assertLess(statistics.mean(errs), 9.0, f"{fname}: mean abs err {statistics.mean(errs):.1f}%")

        # Also validate AMD Zen 3 (21 non-AVX-512 x86-64 kernels)
        z3_kernels = list(pmu_validate.TARGETED_KERNELS) + pmu_validate.generate_random_kernels(False)
        with tempfile.TemporaryDirectory() as td:
            z3_seqs = {}
            for name, _, src in z3_kernels:
                p = os.path.join(td, f"{name}.ode")
                with open(p, "w", encoding="utf-8") as f:
                    f.write(src)
                info = odec.compile_info(p, name)
                obj_p = os.path.join(td, f"{name}.o")
                with open(obj_p, "wb") as f:
                    f.write(info["elf"])
                _, z3_seqs[name] = pmu_validate.extract_loop_seq(obj_p, info["symbol"])
            with open(os.path.join(HERE, "results", "pmu-zen3.json"), "r", encoding="utf-8") as f:
                z3 = json.load(f)
            z3_errs = [
                abs(100.0 * (uica_sim.simulate_loop(z3_seqs[r["name"]], "zen3", iterations=16)["cycles_per_iter"] - r["measured"]) / r["measured"])
                for r in z3["records"]
            ]
            # Unbiased 6-iter window (LCM(2,3)=6) removes period-3 aliasing (`probe_load_mix`
            # reports exact 8/3 = 2.67 vs biased 2.75), keeping total 7-CPU accuracy at 132/169.
            self.assertGreaterEqual(sum(1 for e in z3_errs if e <= 10.0), 16)
            self.assertLess(statistics.mean(z3_errs), 6.0)

        # Also validate Apple M6 and AmpereOne AArch64 + NEON hardware datasets
        import pmu_validate_arm64
        arm_kernels = list(pmu_validate_arm64.TARGETED_KERNELS) + pmu_validate_arm64.generate_random_kernels()
        with tempfile.TemporaryDirectory() as td:
            aseqs = {}
            for name, _, src in arm_kernels:
                p = os.path.join(td, f"{name}.ode")
                with open(p, "w", encoding="utf-8") as f:
                    f.write(src)
                info = odec.compile_info(p, name)
                elf_p = os.path.join(td, f"{name}.o")
                with open(elf_p, "wb") as f:
                    f.write(info["elf"])
                _, _, aseqs[name] = pmu_validate_arm64.extract_arm64_code_and_loop(info["elf"], elf_p, info["symbol"])
            for fname, arch, min_w10, max_mean in (
                ("pmu-apple-m6.json", "apple_m", 17, 8.0),
                ("pmu-ampere1.json", "ampere1", 21, 4.5),
            ):
                with open(os.path.join(HERE, "results", fname), "r", encoding="utf-8") as f:
                    ad = json.load(f)
                aerrs = []
                for rec in ad["records"]:
                    sim = uica_sim.simulate_loop(aseqs[rec["name"]], arch, iterations=16)
                    aerrs.append(abs(100.0 * (sim["cycles_per_iter"] - rec["measured"]) / rec["measured"]))
                aw10 = sum(1 for e in aerrs if e <= 10.0)
                self.assertGreaterEqual(aw10, min_w10, f"{fname}: only {aw10}/24 within 10%")
                self.assertLess(statistics.mean(aerrs), max_mean, f"{fname}: mean abs err {statistics.mean(aerrs):.1f}%")

        # Also check `static_analyze` + `format_report` include `pipeline_sim` for loops.
        src = pmu_validate.TARGETED_KERNELS[0][2]
        t, progs, lms, frms = _compile_and_decode(src, ["probe_fusion_cmp"])
        rep = estimate.static_analyze(progs["k_probe_fusion_cmp"], t, "zen5", lms["k_probe_fusion_cmp"], frms["k_probe_fusion_cmp"])
        self.assertEqual(len(rep["loops"]), 1)
        self.assertEqual(rep["loops"][0]["pipeline_sim"]["fused_pairs"], 1)
        txt = estimate.format_report("probe_fusion_cmp", rep)
        self.assertIn("pipeline sim ~", txt)

    def test_10_static_compile_time_lints_crit_chain_and_all_archs(self):
        """Purely static compile-time diagnostics: broken macro-op fusion, non-eliminated
        self-moves, Apple Silicon NEON <12-chain saturation hint, critical-path source lines,
        cross-CPU `--all-archs` table, and `max_loop_cycles` budget checks (zero execution)."""
        import pmu_validate, pmu_validate_arm64

        # 1. Broken macro-op fusion (`cmp` separated from `jb` by `lea`)
        src_nofuse = pmu_validate.TARGETED_KERNELS[1][2]
        t, progs, lms, frms = _compile_and_decode(src_nofuse, ["probe_nofusion_sep"])
        rep_nf = estimate.static_analyze(progs["k_probe_nofusion_sep"], t, "zen5", lms["k_probe_nofusion_sep"], frms["k_probe_nofusion_sep"], all_archs=True)
        kinds_nf = [x["kind"] for x in rep_nf["loops"][0]["lints"]]
        self.assertIn("broken_macro_fusion", kinds_nf)
        self.assertEqual([r["arch"] for r in rep_nf["loops"][0]["all_archs"]], ["zen5", "zen4", "zen3", "icelake"])
        txt_nf = estimate.format_report("probe_nofusion_sep", rep_nf)
        self.assertIn("hint [broken_macro_fusion]", txt_nf)
        self.assertIn("cross-CPU static estimate", txt_nf)

        # 2. Non-eliminated self-move (`mov rdx, rdx`): flagged on Zen 4 / Ice Lake, clean on Zen 5
        src_selfmov = """target x86_64
fn selfmov as "k_selfmov" {
  xor ecx, ecx
@lp:
  mov rdx, rdx
  add rdx, 1
  add rcx, 1
  cmp rcx, rdi
  jb @lp
  ret
}
"""
        t, progs, lms, frms = _compile_and_decode(src_selfmov, ["selfmov"])
        rep_z4 = estimate.static_analyze(progs["k_selfmov"], t, "zen4", lms["k_selfmov"], frms["k_selfmov"])
        rep_z5 = estimate.static_analyze(progs["k_selfmov"], t, "zen5", lms["k_selfmov"], frms["k_selfmov"])
        self.assertIn("non_eliminated_self_move", [x["kind"] for x in rep_z4["loops"][0]["lints"]])
        self.assertNotIn("non_eliminated_self_move", [x["kind"] for x in rep_z5["loops"][0]["lints"]])

        # 3. Apple Silicon NEON <12 chains hint: 8-reg warns, 16-reg does NOT warn
        src_8 = dict((n, s) for n, _, s in pmu_validate_arm64.TARGETED_KERNELS)["probe_vec_add_wide"]
        src_16 = dict((n, s) for n, _, s in pmu_validate_arm64.TARGETED_KERNELS)["probe_vec_add_16reg"]
        t8, p8, l8, f8 = _compile_and_decode(src_8, ["probe_vec_add_wide"])
        t16, p16, l16, f16 = _compile_and_decode(src_16, ["probe_vec_add_16reg"])
        r8 = estimate.static_analyze(p8["k_probe_vec_add_wide"], t8, "apple_m", l8["k_probe_vec_add_wide"], f8["k_probe_vec_add_wide"])
        r16 = estimate.static_analyze(p16["k_probe_vec_add_16reg"], t16, "apple_m", l16["k_probe_vec_add_16reg"], f16["k_probe_vec_add_16reg"])
        self.assertIn("apple_neon_under_unrolled", [x["kind"] for x in r8["loops"][0]["lints"]])
        self.assertNotIn("apple_neon_under_unrolled", [x["kind"] for x in r16["loops"][0]["lints"]])

        # 4. Critical-path source-line chain + `max_loop_cycles` budget check
        src_dep = dict((n, s) for n, _, s in pmu_validate_arm64.TARGETED_KERNELS)["real_neon_b3_g1"]
        td_t, pd, ld, fd = _compile_and_decode(src_dep, ["real_neon_b3_g1"])
        rd = estimate.static_analyze(pd["k_real_neon_b3_g1"], td_t, "apple_m", ld["k_real_neon_b3_g1"], fd["k_real_neon_b3_g1"], all_archs=True)
        self.assertEqual(rd["loops"][0]["pipeline_sim"]["bottleneck"], "dependency")
        self.assertGreaterEqual(rd["loops"][0]["critical_chain"]["total_cycles"], 30.0)
        self.assertTrue(all(st["line"] is not None for st in rd["loops"][0]["critical_chain"]["steps"]))
        self.assertEqual(estimate.check_budgets(rd, None, {"max_loop_cycles": 40}), [])
        self.assertEqual(len(estimate.check_budgets(rd, None, {"max_loop_cycles": 20})), 1)

    def test_branch_port_saturation(self):
        # Zero-write ops (fused cmp+jcc, jmp) must count toward iter_exec_ends so branch-dense
        # loops report branch-port saturation (6 branches on 2 ports >= 3.0 cyc/iter on Zen 4).
        src_br = """target x86_64
fn scan6 as "k_scan6" {
  xor rcx, rcx
@lp:
  cmp rcx, rsi
  jae @done
  mov r9, rdi
  add r9, rcx
  movzx eax, byte ptr [r9]
  cmp rax, 92
  je @done
  cmp rax, 32
  jb @done
  cmp rax, 34
  je @done
  cmp rax, 126
  ja @done
  add rcx, 1
  jmp @lp
@done:
  ret
}
"""
        t, progs, lms, frms = _compile_and_decode(src_br, ["scan6"])
        rz4 = estimate.static_analyze(progs["k_scan6"], t, "zen4", lms["k_scan6"], frms["k_scan6"])
        self.assertGreaterEqual(rz4["loops"][0]["pipeline_sim"]["cycles_per_iter"], 2.95)
        self.assertEqual(rz4["loops"][0]["pipeline_sim"]["bottleneck"], "ports:ALU0")

    def test_trace_memory_lazy_parse_and_row_cache(self):
        """`trace_memory` lazily parses only executed symbols, still enters called sibling symbols
        not yet parsed, and reuses `_ROW_TEXT_CACHE` across runs."""
        src = """target x86_64
fn leaf as "k_leaf" {
  mov rax, rdi
  add rax, 7
  ret
}
fn caller as "k_caller" {
  call k_leaf
  add rax, 1
  ret
}
"""
        t, progs, lms, _ = _compile_and_decode(src, ["leaf", "caller"])
        # Add a never-called sibling with an invalid row: eager pre-parsing fails; lazy parsing skips it.
        progs_with_dead = dict(progs)
        progs_with_dead["k_never_called"] = [(0, 4, "not_a_real_opcode_xyz r0, r1")]

        estimate._ROW_TEXT_CACHE.clear()
        orig_find = estimate.table.find
        find_calls = [0]

        def counting_find(heads, parsed):
            find_calls[0] += 1
            return orig_find(heads, parsed)

        estimate.table.find = counting_find
        try:
            r1 = estimate.trace_memory(progs_with_dead, "k_caller", t, init_regs={"rdi": 10}, line_maps=lms)
            self.assertTrue(r1["returned"], r1)
            self.assertIsNone(r1["fault"])
            self.assertEqual(r1["final_regs"]["rax"], 18)
            first_finds = find_calls[0]
            self.assertGreater(first_finds, 0)

            # Second run must hit `_ROW_TEXT_CACHE` for every instruction (0 new `table.find` calls).
            r2 = estimate.trace_memory(progs_with_dead, "k_caller", t, init_regs={"rdi": 34}, line_maps=lms)
            self.assertTrue(r2["returned"], r2)
            self.assertEqual(r2["final_regs"]["rax"], 42)
            self.assertEqual(find_calls[0], first_finds)
        finally:
            estimate.table.find = orig_find

        # AArch64 call (`bl`) and tail-jump (`b`) into not-yet-parsed sibling symbols.
        src_arm = """target arm64
fn tail_add as "k_arm_tail" {
  add x0, x0, #5
  ret
}
fn mid as "k_arm_mid" {
  add x0, x0, #3
  b k_arm_tail
}
fn top as "k_arm_top" {
  sub sp, sp, #16
  str x30, [sp]
  bl k_arm_mid
  ldr x30, [sp]
  add sp, sp, #16
  ret
}
"""
        ta, pa, la, _ = _compile_and_decode(src_arm, ["tail_add", "mid", "top"])
        pa_with_dead = dict(pa)
        pa_with_dead["k_arm_dead"] = [(0, 4, "not_a_real_arm_op x0")]
        ra = estimate.trace_memory(pa_with_dead, "k_arm_top", ta, init_regs={"x0": 12}, line_maps=la)
        self.assertTrue(ra["returned"], ra)
        self.assertIsNone(ra["fault"])
        self.assertEqual(ra["final_regs"]["x0"], 20)

    def test_15_stack_reloads_and_callee_loops_excluded_from_cyc_per_b(self):
        """Loop `load_bytes` counts only non-stack buffer loads (never stack reloads),
        and loops with `call`/`bl` omit misleading `cyc/B`."""
        # 1. x86-64 loop: 1-byte buffer load `[rdi + rcx]` + two 8-byte stack reloads `[rsp]` / `[rsp + 8]`
        src_x86 = """target x86_64
fn mix_x86 as "k_mix_x86" {
  sub rsp, 24
  mov rax, 7
  mov [rsp], rax
  mov [rsp + 8], rax
  xor rax, rax
  xor rcx, rcx
@lp:
  movzx edx, byte ptr [rdi]
  mov r8, [rsp]
  mov r9, [rsp + 8]
  add rax, rdx
  add rax, r8
  add rax, r9
  add rdi, 1
  add rcx, 1
  cmp rcx, rsi
  jb @lp
  add rsp, 24
  ret
}
"""
        tx, px, lmx, fx = _compile_and_decode(src_x86, ["mix_x86"])
        rx = estimate.static_analyze(px["k_mix_x86"], tx, "zen5", lmx["k_mix_x86"], fx["k_mix_x86"], all_archs=True)
        self.assertEqual(len(rx["loops"]), 1)
        lpx = rx["loops"][0]
        self.assertEqual(lpx["load_count"], 1)
        self.assertEqual(lpx["load_bytes"], 1)
        self.assertEqual(lpx["stack_load_count"], 2)
        self.assertEqual(lpx["stack_load_bytes"], 16)
        rep_x = estimate.format_report("k_mix_x86", rx, None)
        self.assertIn("across 1 load(s)/1 B", rep_x)
        self.assertIn("stack reload", rep_x)

        # 2. AArch64 loop: 4-byte buffer load `[x0]` + 8-byte stack reload `[sp, #8]`
        src_arm = """target arm64
fn mix_arm as "k_mix_arm" {
  sub sp, sp, #16
  str x1, [sp, #8]
  mov x2, #0
  mov x3, #0
@lp:
  ldr w4, [x0]
  ldr x5, [sp, #8]
  add x3, x3, x4
  add x3, x3, x5
  add x0, x0, #4
  add x2, x2, #4
  cmp x2, x1
  b.lo @lp
  mov x0, x3
  add sp, sp, #16
  ret
}
"""
        ta, pa, lma, fa = _compile_and_decode(src_arm, ["mix_arm"])
        ra = estimate.static_analyze(pa["k_mix_arm"], ta, "apple_m", lma["k_mix_arm"], fa["k_mix_arm"], all_archs=True)
        self.assertEqual(len(ra["loops"]), 1)
        lpa = ra["loops"][0]
        self.assertEqual(lpa["load_count"], 1)
        self.assertEqual(lpa["load_bytes"], 4)
        self.assertEqual(lpa["stack_load_count"], 1)
        self.assertEqual(lpa["stack_load_bytes"], 8)

        # 3. Loop containing a `call`: pipeline sim excludes callees so `cyc/B` MUST be omitted!
        src_call = """target x86_64
fn helper as "k_helper" {
  add rax, 1
  ret
}
fn caller_lp as "k_caller_lp" {
  xor rcx, rcx
  xor rax, rax
@lp:
  movzx edx, byte ptr [rdi]
  add rdi, 1
  call k_helper
  add rcx, 1
  cmp rcx, rsi
  jb @lp
  ret
}
"""
        tc, pc, lmc, fc = _compile_and_decode(src_call, ["helper", "caller_lp"])
        rc = estimate.static_analyze(pc["k_caller_lp"], tc, "zen5", lmc["k_caller_lp"], fc["k_caller_lp"], all_archs=True)
        self.assertEqual(len(rc["loops"]), 1)
        self.assertEqual(rc["loops"][0]["call_count"], 1)
        rep_c = estimate.format_report("k_caller_lp", rc, None)
        self.assertIn("excludes 1 callee(s)", rep_c)
        self.assertNotIn("cyc/B", rep_c)


if __name__ == "__main__":
    unittest.main()
