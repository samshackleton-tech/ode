#!/usr/bin/env pypy3
"""Cold-room visual and prose editor for rendered PDF pages.

Supports three modes while keeping every reviewer strictly zero-history
(no chat history, no session notes, no git log):
  - `paired` (default for <= 8 pages, e.g. quickstart.pdf): sends layout
    telemetry + machine-readable source/page text alongside moderate-DPI PNGs.
  - `split` (default for > 8 pages, e.g. ODE.pdf): runs two specialized calls
    in parallel — a text-only prose/structure editor (Kernighan + Zinsser) and
    a visual layout reviewer (Tufte + Bringhurst) over 2x2 contact sheets plus
    full-resolution zoom PNGs of telemetry-flagged pages.
  - `--lint-only`: zero-cost deterministic layout telemetry and flag check.

Usage:
    pypy3 paper/cold_edit.py paper/ODE.pdf --source paper/ode.typ --mode auto --out report.md
    pypy3 paper/cold_edit.py paper/quickstart.pdf --source docs/QUICKSTART.md --lint-only
"""
from __future__ import annotations

import argparse
import base64
import concurrent.futures
import json
import os
import re
import statistics
import struct
import subprocess
import tempfile
import urllib.request
import xml.etree.ElementTree as ET
import zlib
from pathlib import Path

EN_DASH_FLAG_RE = re.compile(r"(?<![A-Za-z0-9])\u2013[a-z][a-z0-9-]*")


def extract_pdf_telemetry(pdf_path: Path) -> dict:
    """Extract per-page text, bounding-box layout telemetry, and mechanical layout flags."""
    with tempfile.TemporaryDirectory() as td:
        bbox_path = Path(td) / "bbox.html"
        subprocess.run(
            ["pdftotext", "-bbox-layout", str(pdf_path), str(bbox_path)],
            check=True,
        )
        raw_text = subprocess.run(
            ["pdftotext", str(pdf_path), "-"],
            check=True,
            capture_output=True,
            text=True,
        ).stdout
        tree = ET.parse(bbox_path)

    page_texts = [p.strip() for p in raw_text.split("\x0c")]
    root = tree.getroot()
    ns = {"x": "http://www.w3.org/1999/xhtml"}
    xml_pages = root.findall(".//x:page", ns)

    pages = []
    for idx, pg in enumerate(xml_pages, 1):
        w = float(pg.attrib["width"])
        h = float(pg.attrib["height"])
        body_top, body_bot = h * 0.06, h * 0.94
        body_words, line_boxes = [], []
        for ln in pg.findall(".//x:line", ns):
            y0, y1 = float(ln.attrib["yMin"]), float(ln.attrib["yMax"])
            x0, x1 = float(ln.attrib["xMin"]), float(ln.attrib["xMax"])
            wds = [wd.text or "" for wd in ln.findall("x:word", ns)]
            if not wds:
                continue
            if y0 >= body_top and y1 <= body_bot:
                body_words.extend(wds)
                line_boxes.append({"x0": x0, "y0": y0, "x1": x1, "y1": y1, "text": " ".join(wds)})
        max_x = max((b["x1"] for b in line_boxes), default=0.0)
        min_x = min((b["x0"] for b in line_boxes), default=w)
        max_y = max((b["y1"] for b in line_boxes), default=body_top)
        fill_y = max(0.0, min(1.0, (max_y - body_top) / max(1.0, body_bot - body_top)))
        txt = page_texts[idx - 1] if idx - 1 < len(page_texts) else ""
        pages.append({
            "page": idx,
            "width_pt": round(w, 1),
            "height_pt": round(h, 1),
            "words": len(body_words),
            "body_min_x": round(min_x, 1),
            "body_max_x": round(max_x, 1),
            "right_margin_pt": round(w - max_x, 1),
            "body_fill_y": round(fill_y, 2),
            "line_boxes": line_boxes,
            "text": txt,
        })

    non_empty_x = [p["body_max_x"] for p in pages if p["words"] > 0]
    med_max_x = statistics.median(non_empty_x) if non_empty_x else 0.0
    flags = []
    for p in pages:
        pg_num = p["page"]
        if p["words"] > 0 and p["body_max_x"] > med_max_x + 12.0:
            flags.append({
                "page": pg_num, "kind": "right_margin_overflow",
                "detail": f"body xMax={p['body_max_x']}pt exceeds median {med_max_x:.1f}pt (right margin {p['right_margin_pt']}pt)",
            })
        if pg_num == len(pages) and len(pages) > 1 and p["body_fill_y"] < 0.22:
            flags.append({
                "page": pg_num, "kind": "sparse_trailing_page",
                "detail": f"final page fills only {int(p['body_fill_y'] * 100)}% of body height ({p['words']} words)",
            })
        elif pg_num > 1 and p["words"] < 60:
            flags.append({
                "page": pg_num, "kind": "sparse_page",
                "detail": f"body has only {p['words']} words",
            })
        lbs = p["line_boxes"]
        if lbs:
            last = lbs[-1]
            body_h = max(1.0, p["height_pt"] * 0.88)
            rel_y = (last["y0"] - p["height_pt"] * 0.06) / body_h
            toks = last["text"].split()
            if rel_y >= 0.88 and 1 <= len(toks) <= 7 and not last["text"].endswith((".", ";", "}", ")")):
                if re.match(r"^(?:\d+(?:\.\d+)*\s+)?[A-Z]", last["text"]):
                    flags.append({
                        "page": pg_num, "kind": "possible_orphan_heading",
                        "detail": f"bottom-of-page short line `{last['text'][:60]}` at {int(rel_y * 100)}% height",
                    })
        for m in EN_DASH_FLAG_RE.finditer(p["text"]):
            flags.append({
                "page": pg_num, "kind": "en_dash_cli_flag",
                "detail": f"possible ligatured CLI flag `{m.group(0)}` (en-dash instead of `--`)",
            })
        del p["line_boxes"]

    flagged_pages = sorted({f["page"] for f in flags})
    return {
        "pdf": pdf_path.name,
        "n_pages": len(pages),
        "median_body_max_x_pt": round(med_max_x, 1),
        "pages": pages,
        "flags": flags,
        "flagged_pages": flagged_pages,
    }


def format_telemetry_markdown(tel: dict) -> str:
    """Format deterministic PDF layout telemetry as compact markdown."""
    lines = [
        f"## Automated Layout Telemetry: `{tel['pdf']}` ({tel['n_pages']} pages)",
        f"- **Median body xMax:** {tel['median_body_max_x_pt']} pt | **Flagged pages:** {tel['flagged_pages'] or 'none'}",
        "",
        "| Page | Words | Body xMax (pt) | Right Margin (pt) | Body Fill |",
        "| ---: | ---: | ---: | ---: | ---: |",
    ]
    for p in tel["pages"]:
        lines.append(
            f"| {p['page']} | {p['words']} | {p['body_max_x']} | {p['right_margin_pt']} | {int(p['body_fill_y'] * 100)}% |"
        )
    if tel["flags"]:
        lines += ["", "### Deterministic Layout Flags"]
        for fl in tel["flags"]:
            lines.append(f"- **Page {fl['page']}** (`{fl['kind']}`): {fl['detail']}")
    else:
        lines += ["", "- Zero deterministic layout flags triggered."]
    return "\n".join(lines) + "\n"


def _parse_p6_ppm(ppm_path: Path) -> tuple[int, int, bytes]:
    """Parse binary RGB PPM (`P6`) emitted by `pdftoppm` with zero third-party libs."""
    raw = ppm_path.read_bytes()
    if not raw.startswith(b"P6"):
        raise ValueError(f"not a binary P6 PPM: {ppm_path}")
    i, toks = 2, []
    n = len(raw)
    while len(toks) < 3 and i < n:
        while i < n and raw[i] in b" \t\r\n":
            i += 1
        if i < n and raw[i] == ord("#"):
            while i < n and raw[i] != ord("\n"):
                i += 1
            continue
        j = i
        while j < n and raw[j] not in b" \t\r\n":
            j += 1
        toks.append(raw[i:j].decode("ascii"))
        i = j + 1
    w, h, maxv = int(toks[0]), int(toks[1]), int(toks[2])
    if maxv != 255:
        raise ValueError(f"invalid PPM maxval {maxv} in {ppm_path}")
    pixels = raw[i : i + w * h * 3]
    if len(pixels) != w * h * 3:
        raise ValueError(f"truncated PPM payload in {ppm_path}: got {len(pixels)}, expected {w * h * 3}")
    return w, h, pixels


def _png_chunk(tag: bytes, data: bytes) -> bytes:
    return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF)


def write_rgb_png(out_path: Path, width: int, height: int, rgb: bytes) -> None:
    """Encode a 24-bit RGB buffer to standard PNG using pure Python stdlib."""
    stride = width * 3
    rows = bytearray()
    for y in range(height):
        rows.append(0)
        rows.extend(rgb[y * stride : (y + 1) * stride])
    ihdr = struct.pack(">IIBBBBB", width, height, 8, 2, 0, 0, 0)
    png = b"\x89PNG\r\n\x1a\n" + _png_chunk(b"IHDR", ihdr) + _png_chunk(b"IDAT", zlib.compress(bytes(rows), 6)) + _png_chunk(b"IEND", b"")
    out_path.write_bytes(png)


def stitch_contact_sheets(
    ppm_paths: list[Path],
    out_dir: Path,
    *,
    cols: int = 2,
    rows: int = 2,
    gutter: int = 8,
) -> list[tuple[Path, list[int]]]:
    """Stitch rendered page PPMs into crisp cols x rows contact-sheet PNGs."""
    per_sheet = cols * rows
    sheets: list[tuple[Path, list[int]]] = []
    for s_idx in range(0, len(ppm_paths), per_sheet):
        chunk = ppm_paths[s_idx : s_idx + per_sheet]
        imgs = [_parse_p6_ppm(p) for p in chunk]
        cw = max(w for w, _h, _px in imgs)
        ch = max(h for _w, h, _px in imgs)
        out_w = cols * cw + (cols + 1) * gutter
        out_h = rows * ch + (rows + 1) * gutter
        # Neutral light-gray background (#d8d8d8) provides clear page borders
        canvas = bytearray(b"\xd8\xd8\xd8" * (out_w * out_h))
        # Paint empty slots white inside their frame
        for slot in range(per_sheet):
            r_i, c_i = divmod(slot, cols)
            ox = gutter + c_i * (cw + gutter)
            oy = gutter + r_i * (ch + gutter)
            if slot < len(imgs):
                iw, ih, px = imgs[slot]
                for y in range(ih):
                    dst0 = ((oy + y) * out_w + ox) * 3
                    src0 = y * iw * 3
                    canvas[dst0 : dst0 + iw * 3] = px[src0 : src0 + iw * 3]
            else:
                white_row = b"\xff\xff\xff" * cw
                for y in range(ch):
                    dst0 = ((oy + y) * out_w + ox) * 3
                    canvas[dst0 : dst0 + cw * 3] = white_row
        sheet_num = s_idx // per_sheet + 1
        out_p = out_dir / f"sheet-{sheet_num:02d}.png"
        write_rgb_png(out_p, out_w, out_h, bytes(canvas))
        page_nums = list(range(s_idx + 1, s_idx + len(chunk) + 1))
        sheets.append((out_p, page_nums))
    return sheets


def render_pdf_to_pngs(pdf_path: Path, out_dir: Path, dpi: int = 100, pages: list[int] | None = None) -> list[tuple[int, Path]]:
    """Render all or selected 1-indexed pages of a PDF to PNGs via `pdftoppm`."""
    if not pages:
        prefix = out_dir / "page"
        subprocess.run(["pdftoppm", "-png", "-r", str(dpi), str(pdf_path), str(prefix)], check=True)
        return [(idx, p) for idx, p in enumerate(sorted(out_dir.glob("page-*.png")), 1)]
    out: list[tuple[int, Path]] = []
    for pg in sorted(set(pages)):
        prefix = out_dir / f"zoom-{pg:03d}"
        subprocess.run(
            ["pdftoppm", "-png", "-r", str(dpi), "-f", str(pg), "-l", str(pg), str(pdf_path), str(prefix)],
            check=True,
        )
        made = sorted(out_dir.glob(f"zoom-{pg:03d}-*.png"))
        if made:
            out.append((pg, made[0]))
    return out


def render_pdf_contact_sheets(pdf_path: Path, out_dir: Path, dpi: int = 85, cols: int = 2, rows: int = 2) -> list[tuple[Path, list[int]]]:
    """Render PDF pages as PPMs and stitch them into cols x rows contact-sheet PNGs."""
    ppm_dir = out_dir / "ppm"
    ppm_dir.mkdir(parents=True, exist_ok=True)
    subprocess.run(["pdftoppm", "-r", str(dpi), str(pdf_path), str(ppm_dir / "page")], check=True)
    ppms = sorted(ppm_dir.glob("page-*.ppm"))
    if not ppms:
        raise RuntimeError(f"No PPM pages rendered from {pdf_path}")
    return stitch_contact_sheets(ppms, out_dir, cols=cols, rows=rows)


PAIRED_SYSTEM_PROMPT = """\
You are an independent technical editor and book designer combining Brian Kernighan
(ruthless clarity, concrete examples first, minimal mechanism), William Zinsser
(stripping clutter, defensive asides, and author-centered prose), and Edward Tufte /
Robert Bringhurst (calm visual hierarchy, generous spacing, high data-ink ratio).

You have NEVER seen this project before (zero chat history, zero author notes).
You are given BOTH machine-readable text/source AND the rendered PNG pages:
- Read the machine-readable text/source for exact prose, technical accuracy, quotes,
  and source line numbers (never guess tiny characters from images).
- Inspect the rendered PNGs strictly for visual design, typography, spacing, page
  breaks, table layout, diagrams, and visual clutter.

Deliver a concrete, page-by-page critique covering:
1. VISUAL & TYPOGRAPHIC CRAFT (from PNGs + layout telemetry)
2. LEAKED AUTHOR HISTORY & DEFENSIVE CONTRASTS ("instead of X", "no longer Y", "today")
3. MOTIVATION FIRST (sections jumping into syntax/tables before explaining why)
4. CLARITY, PRECISION & TERMS (jargon lacking definition, text/table mismatches)
5. TOP 5 HIGHEST-LEVERAGE EDITS (exact page + source line if available).\
"""

PROSE_SYSTEM_PROMPT = """\
You are an independent cold-room technical editor (Brian Kernighan + William Zinsser).
You have NEVER seen this project before (zero chat history, zero author notes).
You are reviewing ONLY the machine-readable text/source and page index of this monograph
so you can check prose, structure, technical accuracy, and exact quotes without OCR errors.

Deliver a concrete critique covering:
1. LEAKED AUTHOR HISTORY & DEFENSIVE ASIDES ("instead of X", "never Y", "today/now",
   internal milestones) — quote exact phrases and cite page + source line numbers.
2. MOTIVATION FIRST — flag sections jumping into syntax/rules/tables before explaining WHY.
3. CLARITY, PRECISION & NOTATION — terms lacking definition, ambiguous prose, text-vs-table drift.
4. REDUNDANCY & TIGHTENING — prose that can be cut or consolidated cleanly.
5. TOP 5 HIGHEST-LEVERAGE PROSE/STRUCTURAL EDITS (exact source line citations).\
"""

VISUAL_SYSTEM_PROMPT = """\
You are an independent cold-room book designer and typographer (Edward Tufte + Robert Bringhurst).
You have NEVER seen this project before. You are given automated layout telemetry plus
2x2 contact sheets (reading left-to-right, top-to-bottom within each sheet) and any
full-resolution zoom PNGs of flagged pages.

Focus 100% on visual design and typography (a separate text editor covers copy-editing):
1. PAGE BALANCE & BREAKS — orphan/widow headings, awkward page splits, sparse pages.
2. TABLES, CODE BLOCKS & DIAGRAMS — cramped padding, margin overflow, wrapping glitches.
3. TYPOGRAPHIC HIERARCHY & WHITESPACE — heading weight, running headers/footers, visual noise.
4. VERIFY AUTOMATED FLAGS — confirm or dismiss each deterministic telemetry flag.
5. TOP 5 HIGHEST-LEVERAGE VISUAL/LAYOUT EDITS (citing exact page numbers).\
"""


def _format_numbered_source(source_path: Path, max_chars: int = 120000) -> str:
    txt = source_path.read_text(encoding="utf-8", errors="replace")
    numbered = "\n".join(f"{i:4d}: {ln}" for i, ln in enumerate(txt.splitlines(), 1))
    if len(numbered) > max_chars:
        numbered = numbered[:max_chars] + "\n... [truncated]"
    return f"## Source File (`{source_path.name}`, line-numbered)\n```\n{numbered}\n```\n"


def _format_page_text_bundle(tel: dict) -> str:
    parts = [format_telemetry_markdown(tel), "## Extracted Page-Indexed Text\n"]
    for p in tel["pages"]:
        parts.append(f"=== Page {p['page']} ===\n{p['text']}\n")
    return "\n".join(parts)


def build_review_plan(
    pdf_path: Path,
    work_dir: Path,
    *,
    mode: str = "auto",
    source_path: Path | None = None,
    dpi: int = 100,
    sheet_dpi: int = 85,
    zoom_flagged: bool = True,
    max_zoom: int = 4,
) -> dict:
    """Build deterministic telemetry, text/source bundles, and rendered PNGs/contact sheets."""
    tel = extract_pdf_telemetry(pdf_path)
    resolved_mode = ("paired" if tel["n_pages"] <= 8 else "split") if mode == "auto" else mode
    text_bundle = _format_page_text_bundle(tel)
    if source_path is not None and source_path.is_file():
        text_bundle += "\n" + _format_numbered_source(source_path)

    jobs: list[dict] = []
    if resolved_mode == "paired":
        pngs = render_pdf_to_pngs(pdf_path, work_dir, dpi=dpi)
        content: list[dict] = [{"type": "text", "text": text_bundle}]
        img_bytes = 0
        for pg, p in pngs:
            raw = p.read_bytes()
            img_bytes += len(raw)
            b64 = base64.b64encode(raw).decode("ascii")
            content.append({"type": "text", "text": f"--- Rendered Page {pg} ---"})
            content.append({"type": "image_url", "image_url": {"url": f"data:image/png;base64,{b64}"}})
        jobs.append({
            "role": "paired",
            "system": PAIRED_SYSTEM_PROMPT,
            "content": content,
            "n_images": len(pngs),
            "image_bytes": img_bytes,
            "text_chars": len(text_bundle),
        })
    elif resolved_mode == "split":
        jobs.append({
            "role": "prose",
            "system": PROSE_SYSTEM_PROMPT,
            "content": text_bundle,
            "n_images": 0,
            "image_bytes": 0,
            "text_chars": len(text_bundle),
        })
        sheets = render_pdf_contact_sheets(pdf_path, work_dir, dpi=sheet_dpi, cols=2, rows=2)
        vis_intro = format_telemetry_markdown(tel) + (
            f"\nAttached are {len(sheets)} 2x2 contact sheets covering all {tel['n_pages']} pages "
            "(left-to-right, top-to-bottom per sheet), followed by any full-res zoom PNGs of flagged pages.\n"
        )
        vis_content: list[dict] = [{"type": "text", "text": vis_intro}]
        img_bytes, n_imgs = 0, 0
        for s_path, pg_nums in sheets:
            raw = s_path.read_bytes()
            img_bytes += len(raw)
            n_imgs += 1
            b64 = base64.b64encode(raw).decode("ascii")
            vis_content.append({"type": "text", "text": f"--- Contact Sheet (Pages {pg_nums[0]}..{pg_nums[-1]}: {pg_nums}) ---"})
            vis_content.append({"type": "image_url", "image_url": {"url": f"data:image/png;base64,{b64}"}})
        zoom_pages = tel["flagged_pages"][:max_zoom] if zoom_flagged else []
        if zoom_pages:
            for pg, zp in render_pdf_to_pngs(pdf_path, work_dir, dpi=max(dpi, 120), pages=zoom_pages):
                raw = zp.read_bytes()
                img_bytes += len(raw)
                n_imgs += 1
                b64 = base64.b64encode(raw).decode("ascii")
                vis_content.append({"type": "text", "text": f"--- Full-Resolution Zoom: Flagged Page {pg} ---"})
                vis_content.append({"type": "image_url", "image_url": {"url": f"data:image/png;base64,{b64}"}})
        jobs.append({
            "role": "visual",
            "system": VISUAL_SYSTEM_PROMPT,
            "content": vis_content,
            "n_images": n_imgs,
            "image_bytes": img_bytes,
            "text_chars": len(vis_intro),
            "zoom_pages": zoom_pages,
        })
    else:
        raise ValueError(f"invalid mode: {resolved_mode}")

    return {"mode": resolved_mode, "telemetry": tel, "jobs": jobs}


def load_openrouter_key() -> str:
    key = os.environ.get("OPENROUTER_API_KEY")
    if key:
        return key.strip()
    auth_path = Path.home() / ".pi" / "agent" / "auth.json"
    if auth_path.exists():
        with auth_path.open("r", encoding="utf-8") as f:
            data = json.load(f)
        ent = data.get("openrouter")
        if isinstance(ent, dict) and ent.get("key"):
            return str(ent["key"]).strip()
        if isinstance(ent, str) and ent:
            return ent.strip()
    raise RuntimeError("No OpenRouter API key found in OPENROUTER_API_KEY or ~/.pi/agent/auth.json")


def call_openrouter(
    system_prompt: str,
    user_content,
    model: str,
    api_key: str,
    *,
    max_tokens: int = 16000,
    effort: str = "medium",
) -> tuple[str, dict]:
    payload = {
        "model": model,
        "temperature": 0.2,
        "max_tokens": max_tokens,
        "reasoning": {"effort": effort},
        "messages": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_content},
        ],
    }
    req = urllib.request.Request(
        "https://openrouter.ai/api/v1/chat/completions",
        data=json.dumps(payload).encode("utf-8"),
        headers={
            "Authorization": f"Bearer {api_key}",
            "Content-Type": "application/json",
            "HTTP-Referer": "https://github.com/samshackleton-tech/ode",
            "X-Title": "Ode Cold-Room Editor",
        },
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=220) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    msg = data["choices"][0]["message"]
    reply = (msg.get("content") or "").strip()
    if not reply:
        raise RuntimeError(
            f"Empty reply content (usage={data.get('usage')}, finish_reason={data['choices'][0].get('finish_reason')})"
        )
    return reply, (data.get("usage") or {})


def run_cold_review(
    pdf_path: Path,
    *,
    mode: str = "auto",
    source_path: Path | None = None,
    model: str = "anthropic/claude-sonnet-5.5",
    prose_model: str | None = None,
    dpi: int = 100,
    sheet_dpi: int = 85,
    max_tokens: int = 16000,
    effort: str = "medium",
    zoom_flagged: bool = True,
    max_zoom: int = 4,
    dry_run: bool = False,
    call_fn=None,
) -> dict:
    """Execute paired or split cold-room editorial review over a rendered PDF."""
    with tempfile.TemporaryDirectory() as td:
        plan = build_review_plan(
            pdf_path, Path(td), mode=mode, source_path=source_path,
            dpi=dpi, sheet_dpi=sheet_dpi, zoom_flagged=zoom_flagged, max_zoom=max_zoom,
        )
        if dry_run:
            return {"mode": plan["mode"], "telemetry": plan["telemetry"], "jobs": plan["jobs"], "results": [], "markdown": ""}
        api_key = "" if call_fn is not None else load_openrouter_key()
        fn = call_fn or call_openrouter

        def _exec(job: dict) -> dict:
            m = (prose_model or model) if job["role"] == "prose" else model
            reply, usage = fn(job["system"], job["content"], m, api_key, max_tokens=max_tokens, effort=effort)
            return {"role": job["role"], "model": m, "reply": reply, "usage": usage}

        results = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=len(plan["jobs"])) as ex:
            futs = [ex.submit(_exec, j) for j in plan["jobs"]]
            for fut in concurrent.futures.as_completed(futs):
                results.append(fut.result())
        results.sort(key=lambda r: ("paired", "prose", "visual").index(r["role"]))

    parts = [f"# Cold-Room Editorial Review: `{pdf_path.name}` (mode=`{plan['mode']}`)\n", format_telemetry_markdown(plan["telemetry"])]
    for r in results:
        parts.append(f"## Role: `{r['role']}` (`{r['model']}`)\n\n{r['reply']}\n")
    return {
        "mode": plan["mode"],
        "telemetry": plan["telemetry"],
        "jobs": plan["jobs"],
        "results": results,
        "markdown": "\n".join(parts),
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Cold-room source + visual editorial review for rendered PDFs")
    ap.add_argument("pdf", type=Path, help="Path to rendered PDF file")
    ap.add_argument("--source", type=Path, default=None, help="Optional machine-readable source (.typ or .md)")
    ap.add_argument("--mode", choices=["auto", "paired", "split"], default="auto", help="auto: paired<=8p, split>8p")
    ap.add_argument("--model", default="anthropic/claude-sonnet-5.5", help="Multimodal model for paired/visual review")
    ap.add_argument("--prose-model", default=None, help="Optional separate text model for split prose role")
    ap.add_argument("--dpi", type=int, default=100, help="Single-page PNG render DPI (default 100)")
    ap.add_argument("--sheet-dpi", type=int, default=85, help="2x2 contact-sheet DPI in split mode (default 85)")
    ap.add_argument("--max-tokens", type=int, default=16000, help="Completion + reasoning token cap")
    ap.add_argument("--effort", default="medium", help="Reasoning effort (low/medium/high)")
    ap.add_argument("--no-zoom-flagged", action="store_true", help="Skip full-res zoom PNGs of flagged pages")
    ap.add_argument("--max-zoom", type=int, default=4, help="Max flagged zoom pages in split mode (default 4)")
    ap.add_argument("--lint-only", action="store_true", help="Run zero-LLM layout telemetry & flag check only")
    ap.add_argument("--dry-run", action="store_true", help="Build telemetry + sheets and print job summary without API calls")
    ap.add_argument("--out", type=Path, default=None, help="Optional output markdown report path")
    args = ap.parse_args(argv)

    if args.lint_only:
        tel = extract_pdf_telemetry(args.pdf)
        md = format_telemetry_markdown(tel)
        if args.out is not None:
            args.out.write_text(md, encoding="utf-8")
        print(md, end="")
        return 0

    res = run_cold_review(
        args.pdf, mode=args.mode, source_path=args.source, model=args.model,
        prose_model=args.prose_model, dpi=args.dpi, sheet_dpi=args.sheet_dpi,
        max_tokens=args.max_tokens, effort=args.effort,
        zoom_flagged=not args.no_zoom_flagged, max_zoom=args.max_zoom,
        dry_run=args.dry_run,
    )
    if args.dry_run:
        tel = res["telemetry"]
        print(f"DRY_RUN pdf={tel['pdf']} pages={tel['n_pages']} mode={res['mode']} flagged={tel['flagged_pages']}")
        for j in res["jobs"]:
            print(
                f"  role={j['role']:6s} images={j['n_images']:2d} img_kib={j['image_bytes']/1024:7.1f} "
                f"text_chars={j['text_chars']}"
            )
        return 0

    for r in res["results"]:
        print(f"Role `{r['role']}` ({r['model']}) usage: {json.dumps(r['usage'])}", flush=True)
    if args.out is not None:
        args.out.write_text(res["markdown"], encoding="utf-8")
        print(f"Saved report to {args.out}")
    print("\n" + res["markdown"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
