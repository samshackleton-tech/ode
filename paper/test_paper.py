#!/usr/bin/env pypy3
"""Tests of the language report: what it prints is what the repository says.

    pypy3 paper/test_paper.py

- facts.json is what make_facts.py gives now (the report reads its numbers from that file);
- the places that the report's listings are cut from exist in the files they are read from;
- every command the report names is a command of the tool;
- where the verifier is built: the report's example is packed and audited for both processors, the
  answer is `shown`, the contract's identifier is the one in facts.json, and the counts of instructions
  and bytes are those of measured.json.
"""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from xml.etree import ElementTree
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE]

import make_facts

HAVE_VERIFIER = os.path.isfile(os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "accord-verify-lean"))


def read(*parts):
    with open(os.path.join(ROOT, *parts), "r", encoding="utf-8") as f:
        return f.read()


class PaperTests(unittest.TestCase):
    def test_facts_are_current(self):
        self.assertEqual(json.loads(read("paper", "facts.json")), make_facts.facts(),
                         "paper/facts.json is stale: run pypy3 paper/render-paper.py")

    def test_reported_digest_and_literal_canonical_examples(self):
        import ode_canon
        report = read('paper', 'ode.typ')
        with open(os.path.join(ROOT, 'proof-core', 'Object.lean'), 'rb') as f:        # what a file is, exactly
            self.assertIn(ode_canon.blake3_b32(f.read()), report)
        examples = [line for line in report.splitlines() if ' B incl. LF)' in line]
        self.assertEqual(len(examples), 1)
        for line in examples:
            literal = re.search(r'#raw\(block: true, ("[^"]*")\)', line)
            self.assertIsNotNone(literal, line)
            contract = json.loads(literal.group(1)) + '\n'
            data = contract.encode('utf-8')
            self.assertIn(f'({len(data)} B incl. LF)', line)
            self.assertIn(ode_canon.contract_id(data), line)

    def test_figure_1_uses_the_measured_agreement_count(self):
        tables = json.loads(read('paper', 'facts.json'))['tables']
        count = f"{tables['arm64_rows_proved_agree']} of {tables['arm64_rows']} rows"
        self.assertIn(count, read('paper', 'figures', 'fig1-boundary.svg'))

    def test_figure_2_shows_the_identifier_of_facts(self):
        cid = json.loads(read("paper", "facts.json"))["all_zero"]["id"]
        svg = read("paper", "figures", "fig2-canon.svg")
        for part in (cid[:18], cid[18:36], cid[36:]):
            self.assertIn(part, svg)

    def test_figure_2_text_fits_its_panels(self):
        import make_figures
        root = ElementTree.fromstring(read('paper', 'figures', 'fig2-canon.svg'))
        boxes = [[float(b.get(k)) for k in ('x', 'y', 'width', 'height')]
                 for b in root.findall('{*}rect')]
        tokens = [[] for _ in boxes]
        for t in root.findall('{*}text'):
            if t.get('font-family') != 'Menlo' or t.get('text-anchor') != 'start':
                continue
            x, y, size = (float(t.get(k)) for k in ('x', 'y', 'font-size'))
            # Menlo advances by about 0.602 em per glyph. Check the right
            # edge, not only the point at which the line starts.
            end = x + len(t.text) * 0.603 * size
            inside = [i for i, (l, top, w, h) in enumerate(boxes)
                      if l < x and end < l+w-4 and top+size < y < top+h-4]
            self.assertEqual(len(inside), 1, t.text)
            tokens[inside[0]].extend(t.text.split())
        source, canon = make_figures.all_zero_example()
        self.assertEqual(tokens[0], ' '.join(source).split())
        self.assertEqual(tokens[1], canon['canonical'].split())

    def test_listings_are_cut_from_places_that_exist(self):
        az = read("paper", "examples", "all_zero.ode")
        for mark in ('extern "C" fn all_zero(', "    for x86_64 asm {", "    for arm64 asm {"):
            self.assertEqual(az.count(mark), 1, mark)
        az_fn = az[az.index('extern "C" fn all_zero('):]
        self.assertEqual(az_fn.count("\n{\n"), 1)
        quad = read("paper", "examples", "quad.ode")
        step = quad[quad.index("fn step("):]
        self.assertIn("    for arm64 calling {", step)
        self.assertLess(step.index("    for arm64 calling {"), step.index('extern "C" fn quad('))
        ws = read("paper", "examples", "weighted_sum.ode")
        self.assertIn("spec fn weight(", ws)
        self.assertIn('extern "C" fn weighted_sum(', ws)
        xxh = read("std", "xxh64.ode")
        self.assertIn("calling { preserves_all }", xxh)

    def test_the_caller_is_proved_before_what_it_calls_is_there(self):
        sys.path[:0] = [os.path.join(ROOT, d) for d in ("lang", "proof-core", "core", "kcheck", "arm64")]
        import tempfile
        import ode_audit
        import ode_canon
        import ode_link
        examples = os.path.join(HERE, "examples")
        self.assertEqual(ode_canon.canonicalize_file(os.path.join(examples, "answer.ode"))["canonical"], read("paper", "examples", "answer.acc"))
        for arch in ("x86_64", "arm64"):
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as d:
                bob, answer, both = (os.path.join(d, n) for n in ("bob.o", "answer.o", "both.o"))
                r = ode_audit.pack_verified(os.path.join(examples, "bob.ode"), bob, target=arch, verifier="both")
                s = ode_audit.pack_verified(os.path.join(examples, "answer.ode"), answer, target=arch, verifier="both")
                self.assertEqual((r["verdict"], r["requires"], s["verdict"]), ("conditional", [s["contract_b32"]], "shown"))
                self.assertEqual(ode_link.join([Path(f).read_bytes() for f in (bob, answer)], both)["verdict"], "shown")

    def test_commands_named_are_commands_of_the_tool(self):
        tools = {name: read("lang", f"{name}_tool.py") for name in ("accord", "ode")}
        commands = {f"{name} {cmd}" for name, text in tools.items() for cmd in re.findall(r'add_parser\("([\w-]+)"', text)}
        typ = read("paper", "ode.typ")
        named = set(re.findall(r"`((?:accord|ode) [a-z][a-z-]*)", typ))
        self.assertTrue(named, "no command found in the report")
        self.assertEqual(named - commands, set())
        appendix = typ[typ.index("Appendix A ·"):typ.index("Appendix B ·")]
        listed = set(re.findall(r"\[`((?:accord|ode) [a-z][a-z-]*)[ `]", appendix))
        self.assertEqual(listed, commands)
        # Check the reader-facing flags, not the Typst build recipe in a comment.
        import ast
        all_flags = {arg.value for call in ast.walk(ast.parse("\n".join(tools.values())))
                     if isinstance(call, ast.Call) and isinstance(call.func, ast.Attribute)
                     and call.func.attr == 'add_argument' for arg in call.args
                     if isinstance(arg, ast.Constant) and isinstance(arg.value, str)}
        for name, doc in [('Appendix A', appendix), ('Markdown', read('docs', 'QUICKSTART.md')),
                          ('Quickstart', read('paper', 'quickstart.typ'))]:
            with self.subTest(source=name):
                doc = re.sub(r'(?m)^//.*$', '', doc)
                flags = set(re.findall(r'--[a-z][a-z0-9-]*', doc)) - {'--max-'}
                self.assertEqual(flags - all_flags, set())

    def test_quickstart_markdown_and_pdf_synced_and_listings_parse(self):
        sys.path[:0] = [os.path.join(ROOT, "lang")]
        import ode_unified

        md = read("docs", "QUICKSTART.md")
        qtyp = read("paper", "quickstart.typ")
        # 1. Zero placeholders and single-source-of-truth doc sync (no 3rd drifted HL draft)
        self.assertNotIn("<52-char", md, "placeholder digest found in docs/QUICKSTART.md")
        self.assertNotIn("<52-char", qtyp, "placeholder digest found in paper/quickstart.typ")
        self.assertFalse(os.path.exists(os.path.join(ROOT, "paper", "HIGH-LEVEL-ODE-SPEC.md")),
                         "superseded paper/HIGH-LEVEL-ODE-SPEC.md must stay deleted (two live docs only)")
        typ = read("paper", "ode.typ")
        for doc_name, txt in (("docs/QUICKSTART.md", md), ("paper/quickstart.typ", qtyp), ("paper/ode.typ", typ)):
            self.assertIn("default `1600`", txt, f"stale ODE_PROVE_MAX_FACTS default in {doc_name}")
            self.assertNotIn("default `2000`", txt, f"stale ODE_PROVE_MAX_FACTS=2000 in {doc_name}")
        # 2. Same verified std/xxh64.ode & std/vec.ode digests in both editions
        xxh_hash = ode_unified.module_hash_file(os.path.join(ROOT, "std", "xxh64.ode"))
        vec_hash = ode_unified.module_hash_file(os.path.join(ROOT, "std", "vec.ode"))
        self.assertIn(xxh_hash, md)
        self.assertIn(xxh_hash, qtyp)
        self.assertIn(vec_hash, md)
        self.assertIn(vec_hash, qtyp)
        # 2b. Both practitioner editions carry the full-width uint64_t / u64 foreign scalar rule
        self.assertIn("uint64_t", md)
        self.assertIn("uint64_t", qtyp)
        self.assertIn("u64", qtyp)
        # 3. Parse every complete ```ode block in docs/QUICKSTART.md against real Ode 2.0 ode_unified!
        blocks = re.findall(r"```ode\n(.*?)\n```", md, re.S)
        self.assertGreaterEqual(len(blocks), 5)
        stores = [os.path.join(ROOT, "std")]
        for idx, blk in enumerate(blocks):
            if "inline fn " in blk and "\nfn " not in blk and "\nextern " not in blk:
                test_src = blk + '\nextern "C" fn _probe(out dst: [16]u8, a: [16]u8) ensures dst == a stack(0) { return }\n'
                ode_unified.parse_unified(test_src, src=f"quickstart_blk_{idx}.ode", stores=stores)
            else:
                ode_unified.parse_unified(blk, src=f"quickstart_blk_{idx}.ode", stores=stores)

    def test_appendix_b_grammar_is_closed_and_fixtures_match(self):
        sys.path[:0] = [os.path.join(ROOT, "lang")]
        import ode_canon

        typ = read("paper", "ode.typ")
        app_b = typ[typ.index("Appendix B ·"):typ.index("References")]
        raw_blocks = re.findall(r'#raw\(block:\s*true,\s*"(.*?)"\)', app_b, re.S)
        self.assertEqual(len(raw_blocks), 3, "expected 3 grammar blocks in Appendix B")
        grammar = "\n".join(raw_blocks)
        lhs_set = set()
        rhs_tokens = set()
        for raw_line in grammar.splitlines():
            line = re.sub(r"//.*", "", raw_line).strip()
            if not line:
                continue
            if "::=" in line:
                lhs, rhs = line.split("::=", 1)
                lhs_set.add(lhs.strip())
            else:
                rhs = line
            # Strip quoted literals and regex character classes before collecting nonterminal names
            rhs = re.sub(r"'[^']*'", " ", rhs)
            rhs = re.sub(r'\\"[^"]*\\"', " ", rhs)
            rhs = re.sub(r"\[[^\]]*\]", " ", rhs)
            for tok in re.findall(r"\b[A-Za-z_][A-Za-z0-9_]*\b", rhs):
                rhs_tokens.add(tok)
        undefined = sorted(rhs_tokens - lhs_set)
        self.assertEqual(undefined, [], f"undefined nonterminals in Appendix B grammar: {undefined}")

        # The text printed in Table 3 is what the serializer makes of its source.
        made = ode_canon.canonicalize_ode('extern "C" fn magic() -> u64\n  ensures result == 42\n  stack(0)\n{ return 42 }\n', fn_name="magic", target="x86_64")
        self.assertIn(made["contract_id"], typ)
        self.assertIn(made["canonical"].rstrip("\n").replace("\n", "\\n"), typ)

    def test_appendix_b_derives_figure_4_raw_asm(self):
        """Verify Figure 4 raw assembly blocks (with newlines preserved) parse under Dialect 2 and ode_unified."""
        sys.path[:0] = [os.path.join(ROOT, "lang")]
        import ode_unified

        typ = read("paper", "ode.typ")
        app_b = typ[typ.index("Appendix B ·"):typ.index("References")]
        self.assertIn("'place' '{' NL? (place_item NL?)* '}'", app_b)
        az = read("paper", "examples", "all_zero.ode")
        # Must parse verbatim via real ode_unified front end
        ode_unified.parse_unified(az, src="paper/examples/all_zero.ode", stores=[os.path.join(ROOT, "std")])
        # Extract the exact two raw blocks printed in Figure 4 and check newline-bearing place + asm lines
        x86_blk = az[az.index("    for x86_64 asm {"):az.index("    for arm64 asm {")].rstrip()
        arm_blk = az[az.index("    for arm64 asm {"):].rstrip()
        if arm_blk.endswith("}"):
            arm_blk = arm_blk[:-1].rstrip()
        place_item_re = re.compile(
            r"^(name\s+[A-Za-z_]\w*\s*=\s*\w+|slot\s+[A-Za-z_]\w*\s*=\s*\d+|fact\s+.+|"
            r"keep\s+.+|keep_slot\s+.+|keep_vec\s+.+|wrote\s+.+|lane\s+.+|decreases\s+.+)$"
        )
        for label, blk in (("x86_64", x86_blk), ("arm64", arm_blk)):
            inner = blk[blk.index("{") + 1:blk.rindex("}")]
            self.assertIn("place {", inner, f"Figure 4 {label} block missing multi-line place")
            lines = inner.splitlines()
            i = 0
            saw_place_newlines = False
            while i < len(lines):
                ln = re.sub(r"//.*", "", lines[i]).strip()
                i += 1
                if not ln:
                    continue
                if ln == "place {":
                    saw_place_newlines = True
                    items = 0
                    while i < len(lines):
                        pl = re.sub(r"//.*", "", lines[i]).strip()
                        i += 1
                        if pl == "}":
                            break
                        if not pl:
                            continue
                        self.assertRegex(pl, place_item_re, f"non-Dialect-2 place_item in {label}: {pl!r}")
                        items += 1
                    self.assertGreaterEqual(items, 1, f"empty place block in {label}")
                    continue
                if ln.startswith("reg ") or ln.endswith(":"):
                    continue
                # Must be an ASM_INSN (mnemonic + optional operands)
                self.assertRegex(ln, r"^[A-Za-z_][A-Za-z0-9_.]*(\s+.+)?$", f"unexpected asm_stmt in {label}: {ln!r}")
            self.assertTrue(saw_place_newlines, f"Figure 4 {label} did not exercise multi-line place")

    def test_facts_contains_frontend_and_unequal_quad_ids(self):
        f = json.loads(read("paper", "facts.json"))
        self.assertGreater(f["frontend"]["lines"], 0)
        self.assertGreater(f["frontend"]["files"], 0)
        self.assertNotEqual(f["quad"]["x86_64_id"], f["quad"]["arm64_id"])

    def size_of(self, obj, report):
        """The instructions of an object with one function, as the verifier reads them, and its bytes, as the audit says."""
        read = subprocess.run([os.path.join(ROOT, "proof-core", ".lake", "build", "bin", "accord-verify-lean"), "--read", obj], capture_output=True, text=True, check=True)
        said = re.search(r"CODE: +1 function, (\d+) B\n", report)
        self.assertIsNotNone(said, report)
        return sum(line.startswith("i ") for line in read.stdout.splitlines()), int(said[1])

    @unittest.skipUnless(HAVE_VERIFIER, "the verifier (proof-core accord-verify-lean) is not built here")
    def test_example_is_shown_for_both_processors(self):
        facts = json.loads(read("paper", "facts.json"))["all_zero"]
        measured = json.loads(read("paper", "measured.json"))["all_zero"]
        tool, accord = (os.path.join(ROOT, "lang", name) for name in ("ode_tool.py", "accord_tool.py"))
        files = make_facts.AUDIT_FILES
        excluded = {'odec.py', 'ode_unified.py', 'ode2_lower.py', 'prove.py', 'odeprove',
                    'session.py', 'proof_cache.py', 'estimate.py', 'refute_conc.py'}
        self.assertFalse(excluded & {Path(f).name for f in files})
        src = os.path.join(HERE, "examples", "all_zero.ode")
        with tempfile.TemporaryDirectory() as d:
            for name in files:
                dest = Path(d)/name
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(Path(ROOT)/name, dest)
            for target in ("x86_64", "arm64"):
                obj, proof = os.path.join(d, target + ".o"), os.path.join(d, target + ".proof")
                r = subprocess.run([sys.executable, tool, "pack", src, "--fn", "all_zero", "--target", target,
                                    "--out", obj, "--verifier", "both"], capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                r = subprocess.run([sys.executable, accord, "verify", obj, "--verifier", "both",
                                    "--contract", facts["id"]], capture_output=True, text=True)
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                self.assertRegex(r.stdout, r"VERIFIERS:\s+lean \(shown\), rust \(shown\)")
                self.assertRegex(r.stdout, r"VERDICT:\s+shown")
                self.assertIn("accord_" + facts["id"], r.stdout)
                self.assertEqual(self.size_of(obj, r.stdout), (measured[target]["instructions"], measured[target]["bytes"]))

                # Audit the same library using only the documented installation.
                self.assertFalse(os.path.exists(proof))
                received = subprocess.run([sys.executable, '-I', 'lang/accord_tool.py', 'verify', obj,
                                           '--contract', facts['id'],
                                           '--verifier', 'both', '--json'], cwd=d, text=True, capture_output=True)
                self.assertEqual(received.returncode, 0, received.stdout + received.stderr)
                result = json.loads(received.stdout)
                self.assertEqual(result['verdict'], 'shown')
                self.assertEqual({k: v['ok'] for k, v in result['verifiers'].items()},
                                 {'lean': True, 'rust': True})

    @unittest.skipUnless(HAVE_VERIFIER, "the verifier (proof-core accord-verify-lean) is not built here")
    def test_quickstart_hl_example_is_dual_verified(self):
        facts = json.loads(read("paper", "facts.json"))["all_zero"]
        tool, accord = (os.path.join(ROOT, "lang", name) for name in ("ode_tool.py", "accord_tool.py"))
        src = os.path.join(HERE, "examples", "all_zero_hl.ode")
        with tempfile.TemporaryDirectory() as d:
            for target, want in (("x86_64", (13, 48)), ("arm64", (13, 52))):
                obj, proof = os.path.join(d, target + ".o"), os.path.join(d, target + ".proof")
                r = subprocess.run(
                    [sys.executable, tool, "pack", src, "--fn", "all_zero",
                     "--target", target, "--verifier", "both", "--out", obj],
                    capture_output=True, text=True,
                )
                self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
                self.assertIn("VERIFIERS:         lean (shown), rust (shown)", r.stdout)
                self.assertIn("OBLIGATIONS:       requires=0, needs=none, stack=0", r.stdout)
                self.assertIn("TRACE POLICY:      a0, a0.len", r.stdout)
                self.assertIn("accord_" + facts["id"], r.stdout)
                self.assertEqual(self.size_of(obj, r.stdout), want)
                if target == 'arm64':
                    view = subprocess.run([sys.executable, accord, 'verify', obj,
                                           '--contract', facts['id'], '--line', '16'], capture_output=True, text=True)
                    self.assertEqual(view.returncode, 0, view.stdout + view.stderr)
                    book = read('paper', 'quickstart.typ')
                    example = re.search(r'#codebox\("Reading the group [^"]+", "([^"]+)"', book)
                    self.assertIsNotNone(example)
                    actual = iter(' '.join(line.split()) for line in view.stdout.splitlines())
                    for line in example.group(1).split(r'\n'):
                        self.assertIn(' '.join(line.split()), actual, view.stdout)
                    self.assertIn('proof lines 16..16', view.stdout)
                    self.assertFalse(os.path.exists(proof))
                    import delivered
                    self.assertTrue(delivered.proof_of(obj).splitlines()[15].startswith(b'q '))

    @unittest.skipUnless(HAVE_VERIFIER, "the verifier (proof-core accord-verify-lean) is not built here")
    def test_reports_of_an_audit(self):
        """Those in these pages are what `accord verify` prints, but for what changes with the prover: the size of the proof, and so the hash of the file."""
        tool, accord = (os.path.join(ROOT, "lang", name) for name in ("ode_tool.py", "accord_tool.py"))
        lines = lambda text: [" ".join(line.split()) for line in text.splitlines() if not line.split(":")[0].strip() in ("BINARY", "BLAKE3(binary)", "PROOF")]
        with tempfile.TemporaryDirectory() as d:
            printed = {}
            for name in ("all_zero_hl", "quad"):
                obj = os.path.join(d, name + ".o")
                subprocess.run([sys.executable, tool, "pack", os.path.join(HERE, "examples", name + ".ode"), "--target", "arm64", "--verifier", "both", "--out", obj], check=True, capture_output=True)
                cid = re.search(r"accord_([a-z2-7]{52})", subprocess.run([sys.executable, accord, "inspect", obj], check=True, capture_output=True, text=True).stdout)[1]
                printed[name] = subprocess.run([sys.executable, accord, "verify", obj, "--contract", cid, "--verifier", "both"], check=True, capture_output=True, text=True).stdout
            for page, name in ((("docs", "ODE-FOR-AUDITORS.md"), "all_zero_hl"), (("docs", "QUICKSTART.md"), "all_zero_hl"), (("paper", "quickstart.typ"), "all_zero_hl"), (("paper", "ode.typ"), "quad")):
                with self.subTest(page):
                    said, = re.findall(r"BINARY: .*?VERDICT: +shown", read(*page).replace("\\n", "\n"), re.S)
                    self.assertEqual(lines(said), lines(printed[name]))

    def test_advice_guide_examples(self):
        guide = read('advice', 'README.md')
        src = 'paper/examples/all_zero_hl.ode'
        self.assertIn('src=' + src, guide)
        traces = guide.split('```text\n', 1)[1].split('```', 1)[0].splitlines()
        self.assertEqual(len(traces), 2)
        for length, line in zip((0, 64), traces):
            flags = f'--target arm64 --arch ampere1 --trace --arg x1={length}'
            self.assertIn(f'python3 lang/ode_tool.py advise "$src" {flags}\n', guide)
            cmd = [sys.executable, 'lang/ode_tool.py', 'advise', src, *flags.split()]
            for extra, status in (([], 0), (['--max-bytes', '51'], 2)):
                r = subprocess.run(cmd + extra, cwd=ROOT, capture_output=True, text=True)
                self.assertEqual(r.returncode, status, r.stdout + r.stderr)
                self.assertIn('13 instructions, 52 bytes', r.stdout)
                self.assertIn(line, [s.strip() for s in r.stdout.splitlines()])
                if extra:
                    self.assertIn('budget exceeded', r.stdout + r.stderr)

    def test_compare_guide_keeps_path_and_loop_estimates_separate(self):
        text = read('advice', 'README.md').replace('\\\n', ' ')
        command, = re.findall(r'^\./ode compare .*$', text, re.M)
        args = command.split()
        self.assertEqual(args[:4], ['./ode', 'compare', 'paper/examples/all_zero.ode',
                                    'paper/examples/all_zero_hl.ode'])
        r = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        rows = [' '.join(s.split()) for s in r.stdout.splitlines()]
        excerpt = text.split('```text\n')[2].split('```', 1)[0].splitlines()
        expected = [' '.join(line.split()) for line in excerpt]
        self.assertIn('dynamic steps 10 9 -1', expected)
        self.assertIn('path incl. callees (cyc) 10.0 10.0 +0.0', expected)
        for line in expected:
            self.assertIn(line, rows)
        self.assertEqual(sum(s.startswith('icelake ') for s in rows), 2)

    def test_quickstart_std_modules_exist(self):
        self.assertIn("calling { preserves_all }", read("std", "xxh64.ode"))
        self.assertIn("inline fn rotr32(", read("std", "vec.ode"))
        self.assertIn("inline fn load_u16_le(", read("std", "bytes.ode"))
        self.assertIn("inline fn clamp_u64(", read("std", "int.ode"))

    @unittest.skipUnless(HAVE_VERIFIER, "the verifier (proof-core accord-verify-lean) is not built here")
    def test_find_and_the_caller_that_was_proved_first(self):
        """The running example of the Accord report: each part meets its contract, and the two joined meet the caller's."""
        import ode_audit, ode_canon, ode_link
        examples = os.path.join(ROOT, "paper", "examples")
        typ = read("paper", "accord-report.typ")
        cid = ode_canon.contract_id(Path(examples, "find.acc").read_bytes())
        named = json.loads(read("paper", "facts.json"))["accord"]
        self.assertEqual(cid, named["find"]["id"])
        sizes = {"x86_64": (39, 693, 38, 246, 77), "arm64": (52, 728, 60, 246, 112)}
        for arch, (code, proof, callers, callers_proof, joined) in sizes.items():
            with self.subTest(arch=arch), tempfile.TemporaryDirectory() as d:
                find, contains, both = (os.path.join(d, n) for n in ("find.o", "contains.o", "both.o"))
                r = ode_audit.pack_verified(os.path.join(examples, "contains.ode"), contains, target=arch, verifier="both")
                self.assertEqual((r["verdict"], r["requires"]), ("conditional", [cid]))
                s = ode_audit.pack_verified(os.path.join(examples, "find.ode"), find, target=arch, verifier="both")
                self.assertEqual((s["verdict"], s["contract_b32"]), ("shown", cid))
                j = ode_link.join([Path(f).read_bytes() for f in (contains, find)], both)
                self.assertEqual((j["verdict"], j["contract_b32"]), ("shown", r["contract_b32"]))
                self.assertEqual((s["code"]["bytes"], s["proof_bytes"], r["code"]["bytes"], r["proof_bytes"], j["code"]["bytes"]),
                                 (code, proof, callers, callers_proof, joined))
                for number in (code, proof, callers, callers_proof, joined): self.assertIn(f"{number} bytes", typ)
                self.assertEqual(r["contract_b32"], named["contains"]["id"])

    def test_the_accord_report_says_how_a_canonical_text_is_made(self):
        """A program that was written from the report alone makes the same bytes as `accord id`."""
        import ode_audit, ode_canon, test_function_contracts as said, test_meaning
        from canonical_by_the_report import canonical
        here = [p.read_text(encoding="utf-8") for folder in ("examples", "paper/examples") for p in Path(ROOT, folder).rglob("*.acc")]
        self.assertGreater(len(here), 70)
        made = [write(test_meaning.Writer(7000000 + seed, 1 + seed % 3)) for seed in range(300) for write in (test_meaning.Writer.of_a_function, test_meaning.Writer.of_an_executable)]
        same = 0
        for text in (*here, *made, *said.KINDS, *said.typed(), *said.said(said.SAID, True), *said.said(said.OF_PROGRAMS, False)):
            try: want = ode_canon.canonicalize(text)["canonical"]
            except ValueError: continue
            if text not in here and text not in made and ode_audit.unread(want): continue        # (it has no ID)
            self.assertEqual(canonical(text, lambda s: ode_canon.blake3_b32(s.encode())), want, text)
            same += text != want
        self.assertGreater(same, 700)

    def test_every_contract_id_in_the_accord_report_is_that_of_a_contract_here(self):
        """The report takes them from facts.json, which `test_facts_are_current` works out again. None is written into it by hand."""
        self.assertEqual(Path(ROOT, "paper", "ACCORD-REPORT.pdf").read_bytes()[:5], b"%PDF-")
        import ode_canon
        named = json.loads(read("paper", "facts.json"))["accord"]
        report = read("paper", "accord-report.typ")
        self.assertEqual(re.findall(r"\b[a-z2-7]{52}\b", report), [])
        for name in re.findall(r"\bA\.(\w+)\.(?:id|text)\b", report) + re.findall(r'^    \("(\w+)", \[', report, re.M): self.assertIn(name, named)
        for name, c in named.items(): self.assertEqual((ode_canon.blake3_b32(c["text"].encode()), len(c["text"].encode())), (c["id"], c["bytes"]), name)


if __name__ == "__main__":
    unittest.main()
