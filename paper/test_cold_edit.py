#!/usr/bin/env pypy3
"""Unit and causal tests for paper/cold_edit.py dual-encoding cold-room editor."""
from __future__ import annotations

import pathlib
import shutil
import struct
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))
import cold_edit  # noqa: E402

ROOT = HERE.parent


def _make_ppm(path: pathlib.Path, w: int, h: int, rgb: bytes) -> pathlib.Path:
    assert len(rgb) == 3
    path.write_bytes(f"P6\n{w} {h}\n255\n".encode("ascii") + rgb * (w * h))
    return path


class TestColdEdit(unittest.TestCase):
    def test_01_ppm_parse_and_2x2_contact_sheet_png(self):
        with tempfile.TemporaryDirectory() as td:
            d = pathlib.Path(td)
            ppms = [
                _make_ppm(d / f"page-{i}.ppm", 16, 20, bytes([(i * 40) % 256, 80, 160]))
                for i in range(1, 6)
            ]
            sheets = cold_edit.stitch_contact_sheets(ppms, d, cols=2, rows=2, gutter=4)
            self.assertEqual(len(sheets), 2)
            self.assertEqual(sheets[0][1], [1, 2, 3, 4])
            self.assertEqual(sheets[1][1], [5])
            raw = sheets[0][0].read_bytes()
            self.assertTrue(raw.startswith(b"\x89PNG\r\n\x1a\n"))
            # Verify IHDR width & height = 2*16 + 3*4 = 44, 2*20 + 3*4 = 52
            w, h = struct.unpack(">II", raw[16:24])
            self.assertEqual((w, h), (44, 52))

    def test_02_en_dash_cli_flag_regex(self):
        self.assertIsNotNone(cold_edit.EN_DASH_FLAG_RE.search("Run with \u2013target x86_64"))
        self.assertIsNone(cold_edit.EN_DASH_FLAG_RE.search("Run with --target x86_64"))
        self.assertIsNone(cold_edit.EN_DASH_FLAG_RE.search("pages 1\u20135 cover syntax"))

    def test_03_live_pdf_telemetry_and_mode_auto_selection(self):
        qs_pdf = HERE / "quickstart.pdf"
        ode_pdf = HERE / "ODE.pdf"
        if not qs_pdf.is_file() or not ode_pdf.is_file():
            self.skipTest("compiled PDFs not present")
        if not shutil.which("pdftotext") or not shutil.which("pdftoppm"):
            self.skipTest("poppler pdftotext/pdftoppm not installed on this host")

        tel_qs = cold_edit.extract_pdf_telemetry(qs_pdf)
        self.assertEqual(tel_qs["n_pages"], 5)
        self.assertTrue(all(p["words"] > 100 for p in tel_qs["pages"]))
        md_qs = cold_edit.format_telemetry_markdown(tel_qs)
        self.assertIn("Automated Layout Telemetry", md_qs)

        calls_paired = []
        def fake_call(sys_p, content, model, api_key, **kw):
            calls_paired.append((sys_p, content, model))
            return "MOCK_REVIEW_OK", {"total_tokens": 123}

        res_qs = cold_edit.run_cold_review(
            qs_pdf, mode="auto", source_path=ROOT / "docs" / "QUICKSTART.md", call_fn=fake_call,
        )
        self.assertEqual(res_qs["mode"], "paired")
        self.assertEqual(len(calls_paired), 1)
        self.assertEqual(res_qs["jobs"][0]["n_images"], 5)
        # Verify line-numbered source was bundled alongside rendered pages
        paired_text = calls_paired[0][1][0]["text"]
        self.assertIn("Source File (`QUICKSTART.md`, line-numbered)", paired_text)
        self.assertIn("   1: ", paired_text)

        calls_split = []
        def fake_call_split(sys_p, content, model, api_key, **kw):
            calls_split.append((sys_p, content, model))
            return "MOCK_SPLIT_OK", {"total_tokens": 200}

        res_ode = cold_edit.run_cold_review(
            ode_pdf, mode="auto", source_path=HERE / "ode.typ", call_fn=fake_call_split,
        )
        self.assertEqual(res_ode["mode"], "split")
        self.assertEqual([j["role"] for j in res_ode["jobs"]], ["prose", "visual"])
        prose_job, vis_job = res_ode["jobs"]
        self.assertEqual(prose_job["n_images"], 0)
        self.assertIn("Source File (`ode.typ`, line-numbered)", prose_job["content"])
        # Cover each actual page once in the 2x2 sheets, including the last
        # partial sheet, followed by exactly the requested zoom pages.
        tel = res_ode['telemetry']
        self.assertLessEqual(tel['n_pages'], 21)
        pages = list(range(1, tel['n_pages'] + 1))
        groups = [pages[i:i+4] for i in range(0, len(pages), 4)]
        zoom = tel['flagged_pages'][:4]
        labels = [f'--- Contact Sheet (Pages {g[0]}..{g[-1]}: {g}) ---' for g in groups]
        labels += [f'--- Full-Resolution Zoom: Flagged Page {pg} ---' for pg in zoom]
        self.assertEqual(vis_job['zoom_pages'], zoom)
        self.assertEqual(vis_job['n_images'], len(labels))
        self.assertEqual([item['text'] for item in vis_job['content'][1::2]], labels)
        self.assertEqual([item['type'] for item in vis_job['content'][2::2]], ['image_url'] * len(labels))
        self.assertIn("## Role: `prose`", res_ode["markdown"])
        self.assertIn("## Role: `visual`", res_ode["markdown"])


if __name__ == "__main__":
    unittest.main()
