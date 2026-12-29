#!/usr/bin/env python3
"""Deterministic analyzer & report builder for Crucible 36 (`[N]Record` SoA vs AoS vs parallel).

Reads `results.json` from `run_c36.py` and prints/writes a complete empirical
synthesis including per-arm totals, paired McNemar contrasts (`parallel` vs
`soa`, `soa` vs `aos`, `parallel` vs `aos`), 2D `Models x Tasks` matrices per
arm, `table_used` compliance, failure-category breakdown, and passing-cell
code/proof/round metrics.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
import math
from pathlib import Path


def _mcnemar_exact_p(b: int, c: int) -> float:
    n = b + c
    if n == 0:
        return 1.0
    k = min(b, c)
    tail = sum(math.comb(n, i) for i in range(k + 1)) / (2 ** n)
    return min(1.0, 2.0 * tail)


def analyze(data: dict) -> str:
    arms = data["arms"]
    models = data["models"]
    tasks = data["tasks"]
    cells = data["cells"]
    by_key = {(c["task"], c["model"], c["arm"]): c for c in cells}

    lines: list[str] = []
    lines.append("# Crucible 36 Results — `[N]Record` SoA vs. AoS vs. Parallel Arrays")
    lines.append("")
    lines.append(f"- **Pre-registration:** [prereg-crucible36-rec-array.md](prereg-crucible36-rec-array.md)")
    lines.append(f"- **Seed:** `{data['seed']}`")
    lines.append(f"- **Total cells:** `{len(cells)}` (`{len(models)}` models × `{len(tasks)}` tasks × `{len(arms)}` arms)")
    lines.append(f"- **Total passes:** `{sum(c['passed'] for c in cells)}/{len(cells)}` (`{100.0 * sum(c['passed'] for c in cells) / len(cells):.1f}%`)")
    lines.append(f"- **Total API spend:** `${data['total_usd']:.2f}` | **Wall time:** `{data['wall_s']:.1f}s`")
    lines.append("")

    # Section 1: Arm summary table
    lines.append("## 1. Per-Arm Summary (20 Matched `(Task, Model)` Cells per Arm)")
    lines.append("")
    lines.append("Each row aggregates all 20 cells of one arm (`parallel`, `soa`, `aos`): strict dual-verified pass rate (exact pinned CID + 32-vector native execution), passing cells that materialized the arm's multi-field table (`table_used`), total failed turns, mean rounds on passing cells, mean code/proof bytes on passing cells, API cost, and total tool time.")
    lines.append("")
    lines.append("| Arm | Strict Pass | `table_used` (of pass) | Failed Turns | Mean Pass Rounds | Mean Pass Code / Proof | API Spend | API s / Tool s |")
    lines.append("|---|---|---|---|---|---|---|---|")
    arm_stats = {}
    for arm in arms:
        cs = [c for c in cells if c["arm"] == arm]
        ps = [c for c in cs if c["passed"]]
        tu = sum(1 for c in ps if (c.get("final_grade") or {}).get("table_used"))
        ft = sum(c["failed_turns"] for c in cs)
        mr = (sum(c["rounds_used"] for c in ps) / len(ps)) if ps else 0.0
        mc = (sum((c["final_grade"] or {}).get("code_bytes", 0) for c in ps) / len(ps)) if ps else 0.0
        mp = (sum((c["final_grade"] or {}).get("proof_bytes", 0) for c in ps) / len(ps)) if ps else 0.0
        usd = sum(c["cost_usd"] for c in cs)
        apis = sum(c["api_s"] for c in cs)
        tools = sum(c["tool_s"] for c in cs)
        arm_stats[arm] = dict(passes=len(ps), failed_turns=ft, table_used=tu, usd=usd)
        lines.append(
            f"| `{arm}` | **{len(ps)}/{len(cs)}** ({100.0*len(ps)/len(cs):.1f}%) | {tu}/{len(ps)} | {ft} | "
            f"{mr:.2f} | {mc:.0f} B / {mp:.0f} B | ${usd:.2f} | {apis:.1f}s / {tools:.1f}s |"
        )
    lines.append("")

    # Section 2: Paired contrasts
    lines.append("## 2. Paired Contrasts (20 Matched `(Task, Model)` Pairs Each)")
    lines.append("")
    lines.append("Each row compares two arms across the same 20 `(task, model)` pairs, counting both-pass, A-only, B-only, both-fail, exact two-sided McNemar *p*, and net failed-turn delta.")
    lines.append("")
    lines.append("| Contrast (`A` vs `B`) | Both Pass | `A` Only | `B` Only | Both Fail | Net (`B - A`) | McNemar *p* | Failed Turns (`A` vs `B`) |")
    lines.append("|---|---|---|---|---|---|---|---|")
    for a, b in (("parallel", "soa"), ("soa", "aos"), ("parallel", "aos")):
        bp = ao = bo = bf = 0
        for t in tasks:
            for m in models:
                pa = by_key[(t, m, a)]["passed"]
                pb = by_key[(t, m, b)]["passed"]
                if pa and pb: bp += 1
                elif pa and not pb: ao += 1
                elif not pa and pb: bo += 1
                else: bf += 1
        pval = _mcnemar_exact_p(ao, bo)
        fta = arm_stats[a]["failed_turns"]
        ftb = arm_stats[b]["failed_turns"]
        lines.append(
            f"| `{a}` vs `{b}` | {bp} | {ao} | {bo} | {bf} | {bo - ao:+d} | {pval:.3f} | {fta} vs {ftb} ({ftb - fta:+d}) |"
        )
    lines.append("")

    # Section 3: 2D Matrices per Arm
    lines.append("## 3. 2D `(Task × Model)` Matrices by Arm")
    lines.append("")
    lines.append("Each cell shows pass/fail (`🟩` pass / `🟥` fail), rounds used, whether the arm's multi-field table was materialized (`T` = yes, `B` = bypassed), API cost, and API/tool seconds.")
    lines.append("")
    short_m = {m: m.split("/", 1)[1] for m in models}
    for arm in arms:
        lines.append(f"### Arm `{arm}`")
        lines.append("")
        lines.append("| Task | " + " | ".join(f"`{short_m[m]}`" for m in models) + " | Pass |")
        lines.append("|---|" + "---|" * len(models) + "---|")
        for t in tasks:
            row = [f"`{t}`"]
            tp = 0
            for m in models:
                c = by_key[(t, m, arm)]
                if c["passed"]:
                    tp += 1
                    tu = "T" if (c.get("final_grade") or {}).get("table_used") else "B"
                    row.append(f"🟩 r{c['rounds_used']} {tu} ${c['cost_usd']:.2f} {c['api_s']:.0f}s/{c['tool_s']:.1f}s")
                else:
                    cat = (c.get("final_grade") or {}).get("category", "fail")
                    row.append(f"🟥 r{c['rounds_used']} `{cat}` ${c['cost_usd']:.2f}")
            row.append(f"{tp}/{len(models)}")
            lines.append("| " + " | ".join(row) + " |")
        lines.append("")

    # Section 4: Failure-category breakdown across all failing rounds
    lines.append("## 4. Failing-Round Error Breakdown by Arm")
    lines.append("")
    lines.append("Each cell counts total failing rounds (across all 20 cells of that arm) classified by diagnostic category.")
    lines.append("")
    cats_by_arm = {arm: Counter() for arm in arms}
    all_cats = set()
    for c in cells:
        for r in c["rounds"]:
            g = r.get("grade") or {}
            if not g.get("ok"):
                cat = g.get("category", "other_error")
                cats_by_arm[c["arm"]][cat] += 1
                all_cats.add(cat)
    ordered_cats = sorted(all_cats, key=lambda k: -sum(cats_by_arm[a][k] for a in arms))
    lines.append("| Category | " + " | ".join(f"`{a}`" for a in arms) + " | Total |")
    lines.append("|---|" + "---|" * len(arms) + "---|")
    for cat in ordered_cats:
        vals = [cats_by_arm[a][cat] for a in arms]
        lines.append(f"| `{cat}` | " + " | ".join(str(v) for v in vals) + f" | {sum(vals)} |")
    lines.append("")

    # Section 5: Per-model totals
    lines.append("## 5. Per-Model Scoreboard Across Arms")
    lines.append("")
    lines.append("Each row reports a model's pass count per arm (`parallel` / `soa` / `aos`), total passes out of 12, mean cost per task, and mean API/tool seconds per task.")
    lines.append("")
    lines.append("| Model | `parallel` | `soa` | `aos` | Total | $/task | API s / task | Tool s / task |")
    lines.append("|---|---|---|---|---|---|---|---|")
    for m in models:
        cs = [c for c in cells if c["model"] == m]
        by_a = [sum(1 for c in cs if c["arm"] == a and c["passed"]) for a in arms]
        tot = sum(by_a)
        lines.append(
            f"| `{m}` | {by_a[0]}/4 | {by_a[1]}/4 | {by_a[2]}/4 | **{tot}/12** | "
            f"${sum(c['cost_usd'] for c in cs)/len(cs):.3f} | "
            f"{sum(c['api_s'] for c in cs)/len(cs):.1f}s | {sum(c['tool_s'] for c in cs)/len(cs):.2f}s |"
        )
    lines.append("")
    return "\n".join(lines)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("results_json")
    ap.add_argument("--out-md", default="")
    args = ap.parse_args()
    data = json.loads(Path(args.results_json).read_text())
    md = analyze(data)
    if args.out_md:
        Path(args.out_md).write_text(md)
    print(md)


if __name__ == "__main__":
    main()
