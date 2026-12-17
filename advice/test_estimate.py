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
    def test_call_trace_requires_the_body(self):
        for target, call in [('x86_64', '.call helper'), ('arm64', '.bl helper')]:
            program = {'main': [(0, 4, call), (4, 8, '.ret')]}
            with self.subTest(target=target):
                trace = estimate.trace_memory(program, 'main', target)
                self.assertFalse(trace['returned'])
                self.assertIn('helper', trace['fault'])
                self.assertEqual(trace['steps'], 1)
                partial = estimate.analyze_memory(trace, target)
                static = estimate.static_analyze(program['main'], target)
                self.assertTrue(estimate.check_budgets(static, partial, {'max_line_splits': 1}))
                self.assertNotIn('total (cyc)', estimate.compare_reports('a', static, partial, 'b', static, partial))
                program['helper'] = [(0, 4, '.ret')]
                trace = estimate.trace_memory(program, 'main', target)
                self.assertTrue(trace['returned'], trace['fault'])
                self.assertEqual(trace['steps'], 3)

    def test_one_call_includes_helpers_taken_paths_and_overlapping_stores(self):
        for target, call, cmp, skip, store, load, addr in (
            ('x86_64', '.call child', '.cmp 64 (.reg .rdi) (.imm 0)', '.je 12',
             '.mov 64 (.mem .rsi 0) (.reg .rax)', '.mov 32 (.reg .rax) (.mem .rsi 4)', 'rdi'),
            ('arm64', '.bl child', '.cmpi .x0 0', '.beq 12',
             '.str64 .x2 .x1 0', '.ldr32 .x2 .x1 4', 'x0'),
        ):
            def code(*rows):
                return [(4*i, 4*i+4, s) for i, s in enumerate(rows)]
            programs = {'main': code(cmp, skip, call, '.ret'), 'child': code(store, load, '.ret')}
            with self.subTest(target=target):
                def trace(value, **opts):
                    return estimate.trace_call(programs, 'main', target, init_regs={addr: value}, **opts)
                for value, expected in [(0, {'main': 3}), (1, {'main': 4, 'child': 3})]:
                    tr = trace(value)
                    self.assertTrue(tr['returned'], tr['fault'])
                    self.assertEqual(tr['schedule']['instructions'], expected)
                    self.assertEqual(sum(expected.values()), tr['steps'])
                    self.assertEqual(tr['schedule']['calls'], {fn: 1 for fn in expected})
                self.assertGreater(trace(1)['schedule']['cycles'], trace(0)['schedule']['cycles'])
                self.assertIsNone(trace(1, max_steps=4)['schedule'])
                del programs['child']
                self.assertIsNone(trace(1)['schedule'])

    def test_path_distinguishes_taken_conditionals_from_calls_and_returns(self):
        for target, cmp, branch, reg in [
            ('x86_64', '.cmp 64 (.reg .rdi) (.imm 0)', '.je 12', 'rdi'),
            ('arm64', '.cmpi .x0 0', '.beq 12', 'x0'),
        ]:
            code = [(0, 4, cmp), (4, 8, branch), (8, 12, '.nop'), (12, 16, '.ret')]
            for n in (0, 1):
                with self.subTest(target=target, input=n):
                    tr = estimate.trace_call({'main': code}, 'main', target, init_regs={reg: n})
                    self.assertEqual(tr['schedule']['conditional'], 1)
                    self.assertEqual(tr['schedule']['taken'], 1-n)
                    report = estimate.format_report('main', estimate.static_analyze(code, target),
                                                    estimate.analyze_memory(tr, target))
                    self.assertIn(f'conditional branches taken: {1-n} of 1', report)

    def test_memory_compare_is_one_operand_even_when_fused(self):
        # CMP sets two flags from the same eight bytes. Neither the two
        # equations nor front-end fusion change the number of loads.
        cmp = '.cmp 64 (.reg .rax) (.mem .rsi 0)'
        code = [(0, 4, cmp), (4, 8, '.jne 0'), (8, 12, '.ret')]
        static = estimate.static_analyze(code, 'x86_64')
        self.assertEqual(static['memory_footprint']['read_bytes'], 8)
        self.assertEqual(static['loops'][0]['load_bytes'], 8)
        tr = estimate.trace_memory({'main': code}, 'main', 'x86_64', init_regs={'rsi': 61})
        self.assertEqual([(a['addr'], a['size']) for a in tr['accesses'] if a['pc'] == 0], [(61,8)])
        self.assertEqual(estimate.analyze_memory(tr, 'x86_64')['line_splits'], 1)

    def test_intel_ports_above_nine_have_their_own_slots(self):
        sim = estimate.uica_sim
        pipe = sim.PIPELINES['emr']
        groups, *_ = sim._uop_spec_for_row('cmp64_rm', 'alu_mem', pipe)
        self.assertEqual([ps for ps,_ in groups],
                         [['p0','p1','p5','p6','p11'], ['p2','p3','p10']])
        self.assertEqual(groups[0][0], pipe['alu_ports'])
        self.assertEqual(groups[1][0], pipe['load_ports'])
        self.assertEqual(sim.parse_ports('2*FP0123'), [(2, ['FP0','FP1','FP2','FP3'])])
        with self.assertRaises(ValueError):
            sim.parse_ports('1*p23+bad')

    def test_port_data_has_one_source(self):
        import extract_uops
        table = estimate.uica_sim._UOPS_DB
        self.assertEqual(set(table), set(extract_uops.ROW_TO_UOPS))
        for row, costs in table.items():
            for cost in costs.values():
                self.assertIn(cost['uops_name'], extract_uops.ROW_TO_UOPS[row])
        self.assertEqual(estimate.classify_row('lea_idx', 'x86_64'), 'lea')
        for name in ('fmov_d', 'xar_2d'):
            self.assertEqual(estimate.classify_row(name,'arm64'), 'vec_alu')

    def test_register_and_memory_paths_have_different_latencies(self):
        sim = estimate.uica_sim
        for arch in ('zen5', 'icelake'):
            pipe = sim.PIPELINES[arch]
            table = sim._UOPS_DB['cmp64_rm'][pipe['uops_arch']]
            cmp = {'pc': 0, 'row': 'cmp64_rm', 'class': 'alu_mem', 'reads': {'rax', 'rsi'},
                   'mem_ops': [{'dir': 'load', 'base': 'rsi', 'index': None}], 'writes': {'zf','cf'}}
            branch = {'pc': 4, 'row': 'jne', 'class': 'branch', 'reads': {'zf'}, 'writes': set()}
            for src in ('rax','rsi'):
                with self.subTest(arch=arch, src=src):
                    load = {'pc': 8, 'row': 'mov64_rm', 'class': 'load', 'reads': {'rcx'}, 'writes': {src}}
                    latency = sim._UOPS_DB['mov64_rm'][pipe['uops_arch']]['lat']
                    expected = max(table['mem_lat'], latency + table['lat' if src == 'rax' else 'mem_lat'])
                    result = sim.simulate_loop([load, cmp, branch], arch, iterations=1)
                    self.assertEqual(result['fused_pairs'], 1)
                    self.assertEqual(result['cycles_per_iter'], expected)
                    work = sum(result['port_utilization'].get(p,0) for p in pipe['load_ports'])
                    self.assertAlmostEqual(work * expected, 2, delta=.02)
                    self.assertEqual(sim.critical_path_chain([load, cmp], arch)['total_cycles'], expected)

    def test_return_slots_are_read_once(self):
        # The simulated caller pushes a return slot before entry. CALL
        # pushes a second one, and each RET consumes its own slot.
        main = [(0, 5, '.call leaf'), (5, 6, '.ret')]
        tr = estimate.trace_call({'main': main, 'leaf': [(0,1,'.ret')]}, 'main', 'x86_64')
        top = tr['sp_entry']
        self.assertEqual([(a['kind'], a['addr']-top, a['size']) for a in tr['accesses']],
                         [('W',-16,8), ('R',-16,8), ('R',-8,8)])
        self.assertEqual(tr['final_regs']['rsp'], top)
        self.assertEqual(tr['schedule']['conditional'], 0)
        self.assertEqual(tr['schedule']['taken'], 0)
        leaf = estimate.trace_call({'f': [(0,4,'.ret')]}, 'f', 'arm64')
        self.assertEqual(leaf['accesses'], [])

    def test_implicit_return_slot_is_above_the_frame(self):
        # A 16-byte caller alignment puts the second element across a line.
        code = [(0,4,'.sub 64 (.reg .rsp) (.imm 24)'), (4,8,'.xloadu 1 .rsp 8'),
                (8,12,'.add 64 (.reg .rsp) (.imm 24)'), (12,13,'.ret')]
        frame = dict(size=24, fields=[dict(name='data', offset=0, elem=8, bytes=24)])
        tr = estimate.trace_memory({'f': code},'f','x86_64',init_regs={'rsp':0x100010})
        m = estimate.analyze_memory(tr,'x86_64',frame=frame)
        split, = m['details']['line_splits']
        self.assertEqual(split['field'], 'data[1] (sp+8)')

    def test_return_address_is_not_an_input_buffer(self):
        import refute_conc
        for setup, allowed in [([], True), (['.mov 64 (.reg .rax) (.mem .rsp 0)'], False),
                               (['.mov 64 (.mem .rsp 0) (.reg .rax)'], False)]:
            with self.subTest(setup=setup):
                code = [(4*i,4*i+4,row) for i,row in enumerate(setup+['.ret'])]
                tr = estimate.trace_memory({'f':code},'f','x86_64')
                self.assertEqual(refute_conc._outside(tr, {}, 'x86_64', {}) is None, allowed)

    def test_static_load_widths_and_pair_store_offsets_come_from_effects(self):
        code = [(0, 4, '.zload false 1 .rdi 0'), (4, 8, '.zpadddm 3 1 .rsi .rcx 64'),
                (8, 12, '.zbroadcast 4 (.mem .rsi 0)'), (12, 16, '.jne 0')]
        loop, = estimate.static_analyze(code, 'x86_64')['loops']
        self.assertEqual((loop['load_count'],loop['load_bytes']), (3,132))
        for op, size in [('.stnp64 .x1 .x2 .x0 32', 8), ('.stnp128 1 2 .x0 32', 16)]:
            # These two writes share a base register but not an address.
            with self.subTest(op=op):
                _, heads = estimate.load_table('arm64')
                row, bind = estimate._lookup_row_cached('arm64', heads, op)
                stores = estimate._extract_mem_ops(row,bind)
                self.assertEqual([(s['offset'],s['width']) for s in stores], [(32,size),(32+size,size)])

    def test_critical_chain_follows_the_flag_after_a_decrement(self):
        loop, = estimate.static_analyze([(0,4,'.mov 64 (.reg .rcx) (.mem .rdi 0)'),
                                         (4,8,'.dec64 .rcx'), (8,12,'.jne 0')], 'x86_64')['loops']
        self.assertEqual([s['row'] for s in loop['critical_chain']['steps']],
                         ['mov64_rm', 'dec64', 'jne'])

    def test_wide_memory_add_keeps_the_load_latency_and_port(self):
        for arch in ('zen5', 'icelake'):
            with self.subTest(arch=arch):
                sim = estimate.uica_sim
                pipe = sim.PIPELINES[arch]
                expected = sim._UOPS_DB['paddd512m'][pipe['uops_arch']]['mem_lat']
                code = [(0,6,'.zpadddm 3 1 .rsi .rcx 64')]
                cost = estimate.static_analyze(code,'x86_64',arch)['whole_sim']
                self.assertEqual(cost['cycles_per_iter'], expected)
                self.assertTrue(set(pipe['load_ports']) & set(cost['port_utilization']))

    def test_an_early_load_still_costs_time_after_its_register_is_reused(self):
        for target, load, overwrite in [
            ('x86_64', '.mov 64 (.reg .rax) (.mem .rdi 0)', '.mov 64 (.reg .rax) (.imm 7)'),
            ('arm64', '.ldr64 .x0 .x1 0', '.movi .x0 7'),
        ]:
            with self.subTest(target=target):
                code = [(0, 4, load), (4, 8, overwrite), (8, 12, '.ret')]
                arch = estimate.ARCHS[estimate.DEFAULT_ARCH[target]]
                latency = arch['classes']['load']['lat']
                static = estimate.static_analyze(code, target)
                self.assertGreaterEqual(static['whole']['critical_path'], latency)
                tr = estimate.trace_memory({'main': code}, 'main', target)
                self.assertGreaterEqual(estimate.analyze_memory(tr,target)['dyn_compute_cycles'], latency)

    def test_jump_over_code_costs_bytes_not_cycles(self):
        for target, jmp, op in [('x86_64', '.jmp', '.add 64 (.reg .rax) (.reg .rbx)'),
                                ('arm64', '.b', '.add .x0 .x0 .x1')]:
            def skip(n):
                seq = [f'{jmp} {4 * (n+1)}'] + [op]*n + ['.ret']
                return estimate.static_analyze([(i*4, i*4+4, s) for i, s in enumerate(seq)],
                                               target, all_archs=True)
            with self.subTest(target=target):
                a, b = skip(1), skip(21)
                self.assertEqual(a['code_bytes'] + 80, b['code_bytes'])
                self.assertEqual(a['whole']['uops'], b['whole']['uops'])
                self.assertEqual(a['whole_sim']['fe_uops'], b['whole_sim']['fe_uops'])
                self.assertEqual(a['whole_sim']['cycles_per_iter'], b['whole_sim']['cycles_per_iter'])

    def test_fused_branch_leaves_flags_for_a_later_select(self):
        for arch, lines, hi in [('zen5', ['.cmp 64 (.reg .rax) (.reg .rbx)', '.jne 0', '.cmove .rax .rcx'], '.ja 0'),
                                ('apple_m', ['.cmp .x0 .x1', '.bne 0', '.csel_eq .x0 .x2 .x3'], '.bhi 0')]:
            target = estimate.ARCHS[arch]['target']
            def item(pc, line):
                row, bind = estimate._lookup_row_cached(target, estimate.load_table(target)[1], line)
                reads, writes, _, _ = estimate.row_rw(row, bind, target)
                return dict(pc=pc, end=pc+4, len=4, row=row.name, reads=reads, writes=writes,
                            **{'class': estimate.classify_row(row.name, target)})
            with self.subTest(target=target, property='dependency'):
                seq = [item(4*i, s) for i, s in enumerate(lines)]
                full = estimate.uica_sim.simulate_loop(seq, arch)
                independent = estimate.uica_sim.simulate_loop(seq[:-1] + [dict(seq[-1], writes={'other'})], arch)
                self.assertEqual(full['fused_pairs'], 1)
                self.assertGreater(full['cycles_per_iter'], independent['cycles_per_iter'])
            with self.subTest(target=target, property='above'):
                self.assertEqual(item(0, hi)['reads'], {'zf', 'cf'})

    def test_one_call_and_many_paths(self):
        for arch, branch, move, add in (
            ('x86_64', '.je', '.mov 64 (.reg .rax) (.imm 5)', '.add 64 (.reg .rax) (.reg .rbx)'),
            ('arm64', '.beq', '.movi .x0 5', '.add .x0 .x0 .x1'),
        ):
            def report(rows):
                seq = [(4*i, 4*i+4, row) for i, row in enumerate(rows)]
                return estimate.static_analyze(seq, arch, all_archs=True)
            with self.subTest(arch=arch, property='one invocation'):
                result = report([move] + [add]*20 + ['.ret'])
                self.assertGreaterEqual(result['whole_sim']['cycles_per_iter'], 20)
                for entry in result['whole_all_archs']:
                    self.assertGreaterEqual(entry['cycles_per_iter'], 20)
            with self.subTest(arch=arch, property='path limit'):
                diamonds = [[f'{branch} {8*(i+1)}', '.nop'] for i in range(10)]
                for n, limited in [(9, False), (10, True)]:
                    r = report(sum(diamonds[:n], []) + ['.ret'])
                    self.assertEqual(r['paths']['count'], 512)
                    self.assertEqual(r['paths']['truncated'], limited)
                    self.assertEqual('worst_lower_bound' in r['paths'], not limited)
                    self.assertEqual('path limit' in estimate.format_report('diamonds', r), limited)
                    self.assertEqual(r['whole']['compute_lower_bound'] is None, limited)
                    comparison = estimate.compare_reports('a', r, None, 'b', r, None)
                    self.assertEqual('critical path (cyc)' in comparison, not limited)

    def test_frame_hints_describe_local_static_accesses(self):
        for target, store, load, split, call in (
            ('x86_64', '.mov 64 (.mem .rsp 0) (.reg .rax)', '.xloadu 0 .rsp 0', '.je 8', '.call f'),
            ('arm64', '.str64_sp .x0 0', '.ldr128_sp 0 0', '.beq 8', '.bl f'),
        ):
            def hints(rows):
                seq = [(i*4, i*4+4, s) for i,s in enumerate(rows)]
                r = estimate.static_analyze(seq, target)
                return {h['kind']: h for h in r['hints']}
            with self.subTest(target=target):
                self.assertIn('stlf-width', hints([store, load]))
                for gap in ([call], ['.nop']*200):
                    self.assertNotIn('stlf-width', hints([store, *gap, load]))
                self.assertNotIn('stlf-width', hints([split, store, load]))
                self.assertNotIn('stlf-width', hints([split[:-1] + '12', store, '.ret', load]))
        hint = estimate.static_analyze([
            (0, 4, '.sub 64 (.reg .rsp) (.imm 24)'), (4, 8, '.xloadu 0 .rsp 8'), (8, 12, '.ret')
        ], 'x86_64')['hints']
        message = next(h['message'] for h in hint if h['kind'] == 'stack-align')
        self.assertIn('static', message)
        self.assertNotIn('rsp % 16 == 8', message)

    def test_prefetch_is_not_a_store(self):
        for target, touch, load in [('x86_64', '.prefetcht0 .rdi 0', '.xloadu 0 .rdi 0'),
                                    ('arm64', '.prfm_l1 .x0 0', '.ldr128 0 .x0 0')]:
            with self.subTest(target=target):
                program = {'f': [(0, 4, touch), (4, 8, load), (8, 12, '.ret')]}
                trace = estimate.trace_memory(program, 'f', target)
                result = estimate.analyze_memory(trace, target)
                self.assertTrue(result['returned'])
                self.assertEqual(result['writes'], 0)
                self.assertEqual(result['stlf_partial'], 0)

    def test_arm_mix_apple_vs_ampere_icache_lines(self):
        import calibrate
        t, progs, lmaps, frames = _compile_and_decode(calibrate.ARM_MIX_ALIGN_ODE, ["arm_mix16_6"])
        rep_apple = estimate.static_analyze(progs["arm_mix16_6"], t, "apple_m", lmaps["arm_mix16_6"], frames["arm_mix16_6"])
        rep_amp = estimate.static_analyze(progs["arm_mix16_6"], t, "ampere1", lmaps["arm_mix16_6"], frames["arm_mix16_6"])
        self.assertEqual(rep_apple["code_bytes"], len(progs["arm_mix16_6"]) * 4)
        self.assertEqual(rep_apple["frame_bytes"], 96)
        # Fits in 1 Apple M 128 B cache line, needs 2 AmpereOne 64 B cache lines
        self.assertEqual(rep_apple["icache_lines"], 1)
        self.assertEqual(rep_amp["icache_lines"], 2)
        self.assertGreater(rep_apple["whole"]["compute_lower_bound"], 0)
        self.assertGreater(rep_amp["whole"]["compute_lower_bound"], 0)

    def test_zen4_double_pumps_512bit_over_zen5(self):
        import calibrate
        t, progs, lmaps, frames = _compile_and_decode(calibrate.X86_P16_ALIGN_ODE, ["cal_x86_p16"])
        rep_z5 = estimate.static_analyze(progs["cal_x86_p16"], t, "zen5", lmaps["cal_x86_p16"], frames["cal_x86_p16"])
        rep_z4 = estimate.static_analyze(progs["cal_x86_p16"], t, "zen4", lmaps["cal_x86_p16"], frames["cal_x86_p16"])
        rep_ice = estimate.static_analyze(progs["cal_x86_p16"], t, "icelake", lmaps["cal_x86_p16"], frames["cal_x86_p16"])
        # Zen 4 double-pumps 512-bit AVX-512 execution, so its vector throughput and compute bound exceed Zen 5's
        self.assertGreater(rep_z4["whole"]["unit_throughput"]["vec"], rep_z5["whole"]["unit_throughput"]["vec"])
        self.assertGreater(rep_z4["whole"]["compute_lower_bound"], rep_z5["whole"]["compute_lower_bound"])
        self.assertGreater(rep_ice["whole"]["compute_lower_bound"], 0)
        self.assertGreaterEqual(len(rep_z5["loops"]), 1)

    def test_adler32_loop_alignment_advice(self):
        import calibrate
        t, progs, lmaps, frames = _compile_and_decode(calibrate._make_adler_ode("ode_adler32", 34), ["ode_adler32"])
        rep = estimate.static_analyze(progs["ode_adler32"], t, "zen5", lmaps["ode_adler32"], frames["ode_adler32"])
        self.assertEqual(len(rep["loops"]), 1)
        lp = rep["loops"][0]
        self.assertGreater(lp["icache_lines"], lp["min_icache_lines"])
        self.assertTrue(lp["align_saves_line"])


class HazardTests(unittest.TestCase):
    def test_line_split_and_page_crossing_arm64_sizes(self):
        # One 16-byte NEON load from [x1] and store to [x0]
        src = """extern "C" fn t_copy16() -> u64 ensures result == 0 stack(0) {
  for arm64 asm {
    ld1 {v0.4s}, [x1]
    st1 {v0.4s}, [x0]
    ret
  }
}
"""
        target, progs, lmaps, frames = _compile_and_decode(src, ["t_copy16"])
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
        src_clean = """extern "C" fn t_clean() -> u64 ensures result == 0 stack(0) {
  for arm64 asm {
    sub sp, sp, 16
    str x0, [sp, 0]
    ldr x1, [sp, 0]
    add sp, sp, 16
    ret
  }
}
"""
        # Partial STLF: two 8 B stores to [sp, 0] and [sp, 8], then one 16 B vector load from [sp]
        src_partial = """extern "C" fn t_partial() -> u64 ensures result == 0 stack(0) {
  for arm64 asm {
    sub sp, sp, 16
    str x0, [sp, 0]
    str x1, [sp, 8]
    add x2, sp, 0
    ld1 {v0.4s}, [x2]
    add sp, sp, 16
    ret
  }
}
"""
        t1, p1, lm1, _ = _compile_and_decode(src_clean, ["t_clean"])
        mc = estimate.analyze_memory(estimate.trace_memory(p1, "t_clean", t1, line_maps=lm1), t1, "apple_m")
        self.assertEqual(mc["stlf_clean"], 1)
        self.assertEqual(mc["stlf_partial"], 0)

        t2, p2, lm2, _ = _compile_and_decode(src_partial, ["t_partial"])
        mp = estimate.analyze_memory(estimate.trace_memory(p2, "t_partial", t2, line_maps=lm2), t2, "apple_m")
        self.assertEqual(mp["stlf_partial"], 1)
        self.assertEqual(mp["details"]["stlf_partial"][0]["load_line"], 7)
        self.assertGreater(mp["hazard_cycles"], 0)

    def test_4k_aliasing_positive_and_negative_x86(self):
        # Store 8 B to [rdi], then immediately load 8 B from [rsi]
        src = """extern "C" fn t_st_ld() -> u64 ensures result == 0 stack(0) {
  for x86_64 asm {
    mov qword ptr [rdi], rdx
    mov rax, qword ptr [rsi]
    ret
  }
}
"""
        target, progs, lmaps, _ = _compile_and_decode(src, ["t_st_ld"])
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

    def test_low_twelve_bit_overlap_wraps_at_a_page_edge(self):
        for target, store, load, base, src in [
            ('x86_64', '.mov 64 (.mem .rdi 0) (.reg .rax)', '.mov 64 (.reg .rax) (.mem .rsi 0)', 'rdi', 'rsi'),
            ('arm64', '.str64 .x2 .x0 0', '.ldr64 .x2 .x1 0', 'x0', 'x1'),
        ]:
            arch = 'zen5' if target == 'x86_64' else 'ampere1'
            prog = {'f': [(0,4,store), (4,8,load), (8,12,'.ret')]}
            for a,b in [(4093,4),(4,4093),(4093,5),(5,4093)]:
                with self.subTest(target=target, a=a, b=b):
                    tr = estimate.trace_memory(prog, 'f', target, init_regs={base: 0x100000+a, src: 0x200000+b})
                    rep = estimate.analyze_memory(tr,target,arch)
                    matches = [x for x in rep['details']['alias_4k'] if x['load_pc']==4]
                    self.assertEqual(len(matches), int(min(a,b) == 4))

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
        import calibrate
        t, progs, lmaps, frames = _compile_and_decode(calibrate.ARM_MIX_ALIGN_ODE, ["arm_mix16_3", "arm_mix16_again", "arm_mix16_6"])
        st = estimate.static_analyze(progs["arm_mix16_6"], t, "ampere1", lmaps["arm_mix16_6"], frames["arm_mix16_6"])
        tr_good = estimate.trace_memory(progs, "arm_mix16_6", t,
                                        init_regs={"x0": 0x100000, "x1": 0x110400, "x2": 0x120800}, line_maps=lmaps)
        tr_bad = estimate.trace_memory(progs, "arm_mix16_6", t,
                                       init_regs={"x0": 0x100007, "x1": 0x110407, "x2": 0x120807}, line_maps=lmaps)
        mg = estimate.analyze_memory(tr_good, t, "ampere1", frames["arm_mix16_6"])
        mb = estimate.analyze_memory(tr_bad, t, "ampere1", frames["arm_mix16_6"])
        self.assertTrue(mg["returned"])
        self.assertGreater(mg["steps"], 20)
        self.assertEqual(mg["line_splits"], 0)
        self.assertGreater(mb["line_splits"], 0)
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
        src_split = """extern "C" fn t_two_arms() -> u64 ensures result == 0 stack(0) {
  for arm64 asm {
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
}
"""
        t, progs, lmaps, frames = _compile_and_decode(src_split, ["t_two_arms"])
        rep = estimate.static_analyze(progs["t_two_arms"], t, "apple_m", lmaps["t_two_arms"], frames["t_two_arms"])
        self.assertIsNotNone(rep["paths"])
        self.assertEqual(rep["paths"]["count"], 2)
        self.assertLessEqual(rep["whole"]["critical_path"], 4.0)

        src_early = """extern "C" fn t_early() -> u64 ensures result == 0 stack(0) {
  for arm64 asm {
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
}
"""
        src_fall = """extern "C" fn t_fall() -> u64 ensures result == 0 stack(0) {
  for arm64 asm {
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
}
"""
        t1, p1, lm1, f1 = _compile_and_decode(src_early, ["t_early"])
        t2, p2, lm2, f2 = _compile_and_decode(src_fall, ["t_fall"])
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
        rep = estimate.static_analyze(progs["probe_fusion_cmp"], t, "zen5", lms["probe_fusion_cmp"], frms["probe_fusion_cmp"])
        self.assertEqual(len(rep["loops"]), 1)
        self.assertEqual(rep["loops"][0]["pipeline_sim"]["fused_pairs"], 1)
        txt = estimate.format_report("probe_fusion_cmp", rep)
        self.assertIn("pipeline sim ~", txt)

    def test_10_static_compile_time_lints_crit_chain_and_all_archs(self):
        import pmu_validate, pmu_validate_arm64

        src_nofuse = pmu_validate.TARGETED_KERNELS[1][2]
        t, progs, lms, frms = _compile_and_decode(src_nofuse, ["probe_nofusion_sep"])
        rep_nf = estimate.static_analyze(progs["probe_nofusion_sep"], t, "zen5", lms["probe_nofusion_sep"], frms["probe_nofusion_sep"], all_archs=True)
        kinds_nf = [x["kind"] for x in rep_nf["loops"][0]["lints"]]
        self.assertIn("broken_macro_fusion", kinds_nf)
        self.assertEqual([r["arch"] for r in rep_nf["loops"][0]["all_archs"]], ["zen5", "zen4", "zen3", "icelake"])
        txt_nf = estimate.format_report("probe_nofusion_sep", rep_nf)
        self.assertIn("hint [broken_macro_fusion]", txt_nf)
        self.assertIn("cross-CPU static estimate", txt_nf)

        src_selfmov = """extern "C" fn k_selfmov() -> u64 ensures result == 0 stack(0) {
  for x86_64 asm {
    xor ecx, ecx
  @lp:
    mov rdx, rdx
    add rdx, 1
    add rcx, 1
    cmp rcx, rdi
    jb @lp
    ret
  }
}
"""
        t, progs, lms, frms = _compile_and_decode(src_selfmov, ["k_selfmov"])
        rep_z4 = estimate.static_analyze(progs["k_selfmov"], t, "zen4", lms["k_selfmov"], frms["k_selfmov"])
        rep_z5 = estimate.static_analyze(progs["k_selfmov"], t, "zen5", lms["k_selfmov"], frms["k_selfmov"])
        self.assertIn("non_eliminated_self_move", [x["kind"] for x in rep_z4["loops"][0]["lints"]])
        self.assertNotIn("non_eliminated_self_move", [x["kind"] for x in rep_z5["loops"][0]["lints"]])

        src_8 = dict((n, s) for n, _, s in pmu_validate_arm64.TARGETED_KERNELS)["probe_vec_add_wide"]
        src_16 = dict((n, s) for n, _, s in pmu_validate_arm64.TARGETED_KERNELS)["probe_vec_add_16reg"]
        t8, p8, l8, f8 = _compile_and_decode(src_8, ["probe_vec_add_wide"])
        t16, p16, l16, f16 = _compile_and_decode(src_16, ["probe_vec_add_16reg"])
        r8 = estimate.static_analyze(p8["probe_vec_add_wide"], t8, "apple_m", l8["probe_vec_add_wide"], f8["probe_vec_add_wide"])
        r16 = estimate.static_analyze(p16["probe_vec_add_16reg"], t16, "apple_m", l16["probe_vec_add_16reg"], f16["probe_vec_add_16reg"])
        self.assertIn("apple_neon_under_unrolled", [x["kind"] for x in r8["loops"][0]["lints"]])
        self.assertNotIn("apple_neon_under_unrolled", [x["kind"] for x in r16["loops"][0]["lints"]])

        src_dep = dict((n, s) for n, _, s in pmu_validate_arm64.TARGETED_KERNELS)["real_neon_b3_g1"]
        td_t, pd, ld, fd = _compile_and_decode(src_dep, ["real_neon_b3_g1"])
        rd = estimate.static_analyze(pd["real_neon_b3_g1"], td_t, "apple_m", ld["real_neon_b3_g1"], fd["real_neon_b3_g1"], all_archs=True)
        self.assertEqual(rd["loops"][0]["pipeline_sim"]["bottleneck"], "dependency")
        self.assertGreaterEqual(rd["loops"][0]["critical_chain"]["total_cycles"], 30.0)
        self.assertTrue(all(st["line"] is not None for st in rd["loops"][0]["critical_chain"]["steps"]))
        self.assertEqual(estimate.check_budgets(rd, None, {"max_loop_cycles": 40}), [])
        self.assertEqual(len(estimate.check_budgets(rd, None, {"max_loop_cycles": 20})), 1)

    def test_branch_port_saturation(self):
        src_br = """extern "C" fn k_scan6() -> u64 ensures result == 0 stack(0) {
  for x86_64 asm {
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
}
"""
        t, progs, lms, frms = _compile_and_decode(src_br, ["k_scan6"])
        rz4 = estimate.static_analyze(progs["k_scan6"], t, "zen4", lms["k_scan6"], frms["k_scan6"])
        self.assertGreaterEqual(rz4["loops"][0]["pipeline_sim"]["cycles_per_iter"], 2.95)
        self.assertEqual(rz4["loops"][0]["pipeline_sim"]["bottleneck"], "ports:ALU0")

    def test_trace_memory_lazy_parse_and_row_cache(self):
        src = """extern "C" fn k_leaf() -> u64 ensures result == 0 stack(0) {
  for x86_64 asm {
    mov rax, rdi
    add rax, 7
    ret
  }
}
extern "C" fn k_caller() -> u64 ensures result == 0 stack(0) {
  for x86_64 asm {
    call k_leaf
    add rax, 1
    ret
  }
}
"""
        t, progs, lms, _ = _compile_and_decode(src, ["k_leaf", "k_caller"])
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

            r2 = estimate.trace_memory(progs_with_dead, "k_caller", t, init_regs={"rdi": 34}, line_maps=lms)
            self.assertTrue(r2["returned"], r2)
            self.assertEqual(r2["final_regs"]["rax"], 42)
            self.assertEqual(find_calls[0], first_finds)
        finally:
            estimate.table.find = orig_find

        src_arm = """extern "C" fn k_arm_tail() -> u64 ensures result == 0 stack(0) {
  for arm64 asm {
    add x0, x0, #5
    ret
  }
}
extern "C" fn k_arm_mid() -> u64 ensures result == 0 stack(0) {
  for arm64 asm {
    add x0, x0, #3
    b k_arm_tail
  }
}
extern "C" fn k_arm_top() -> u64 ensures result == 0 stack(0) {
  for arm64 asm {
    sub sp, sp, #16
    str x30, [sp]
    bl k_arm_mid
    ldr x30, [sp]
    add sp, sp, #16
    ret
  }
}
"""
        ta, pa, la, _ = _compile_and_decode(src_arm, ["k_arm_tail", "k_arm_mid", "k_arm_top"])
        pa_with_dead = dict(pa)
        pa_with_dead["k_arm_dead"] = [(0, 4, "not_a_real_arm_op x0")]
        ra = estimate.trace_memory(pa_with_dead, "k_arm_top", ta, init_regs={"x0": 12}, line_maps=la)
        self.assertTrue(ra["returned"], ra)
        self.assertIsNone(ra["fault"])
        self.assertEqual(ra["final_regs"]["x0"], 20)

    def test_15_stack_reloads_and_callee_loops_excluded_from_cyc_per_b(self):
        src_x86 = """extern "C" fn k_mix_x86() -> u64 ensures result == 0 stack(0) {
  for x86_64 asm {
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
}
"""
        tx, px, lmx, fx = _compile_and_decode(src_x86, ["k_mix_x86"])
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

        src_arm = """extern "C" fn k_mix_arm() -> u64 ensures result == 0 stack(0) {
  for arm64 asm {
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
}
"""
        ta, pa, lma, fa = _compile_and_decode(src_arm, ["k_mix_arm"])
        ra = estimate.static_analyze(pa["k_mix_arm"], ta, "apple_m", lma["k_mix_arm"], fa["k_mix_arm"], all_archs=True)
        self.assertEqual(len(ra["loops"]), 1)
        lpa = ra["loops"][0]
        self.assertEqual(lpa["load_count"], 1)
        self.assertEqual(lpa["load_bytes"], 4)
        self.assertEqual(lpa["stack_load_count"], 1)
        self.assertEqual(lpa["stack_load_bytes"], 8)

        src_call = """extern "C" fn k_helper() -> u64 ensures result == 0 stack(0) {
  for x86_64 asm {
    add rax, 1
    ret
  }
}
extern "C" fn k_caller_lp() -> u64 ensures result == 0 stack(0) {
  for x86_64 asm {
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
}
"""
        tc, pc, lmc, fc = _compile_and_decode(src_call, ["k_helper", "k_caller_lp"])
        rc = estimate.static_analyze(pc["k_caller_lp"], tc, "zen5", lmc["k_caller_lp"], fc["k_caller_lp"], all_archs=True)
        self.assertEqual(len(rc["loops"]), 1)
        self.assertEqual(rc["loops"][0]["call_count"], 1)
        rep_c = estimate.format_report("k_caller_lp", rc, None)
        self.assertIn("excludes 1 callee(s)", rep_c)
        self.assertNotIn("cyc/B", rep_c)


if __name__ == "__main__":
    unittest.main()
