#!/usr/bin/env python3
"""
Automated manuscript parity verifier: parses EVERY column of Tables 1 and 2
(including exact Q(sqrt(2)) expressions in Table 1 and scientific-notation
approximations in Table 2) and context-anchored headline constants from
paper/main.tex, checking digit-by-digit agreement against
verify/exact_certificate.json and verify/hp_summary.json.
"""

from __future__ import annotations

import json
import re
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = REPO_ROOT / "paper" / "main.tex"
CERT_PATH = REPO_ROOT / "verify" / "exact_certificate.json"
HP_PATH = REPO_ROOT / "verify" / "hp_summary.json"
LEAN_PATH = REPO_ROOT / "lean" / "TiltedCH.lean"


def extract_table_rows(tex: str, label: str) -> list[list[str]]:
    m = re.search(
        rf"\\label\{{{re.escape(label)}\}}.*?\\midrule(.*?)\\bottomrule",
        tex,
        flags=re.DOTALL,
    )
    assert m is not None, f"Table {label} not found"
    body = m.group(1)
    rows = []
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("%"):
            continue
        assert line.endswith(r"\\"), f"Unexpected row ending in {label}: {line}"
        line = line[:-2].strip()
        cells = [c.strip() for c in line.split("&")]
        rows.append(cells)
    return rows


def expected_t1_exact_latex(d: int) -> str:
    """Exact reduced LaTeX form of (floor(d/2)/d)*(sqrt(2)-1)."""
    fr = Fraction(d // 2, d)
    num, den = fr.numerator, fr.denominator
    if num == 1:
        return rf"(\sqrt{{2}}-1)/{den}"
    return rf"{num}(\sqrt{{2}}-1)/{den}"


def verify_tex_content(tex: str, cert: dict, hp_data: dict, lean_lines: int) -> tuple[int, int]:
    hp = hp_data["part_a_50digit_mpmath"]
    consts = hp["constants"]

    # 1. Single documentclass + canonical author + zero accented Lluis
    assert tex.count(r"\documentclass") == 1
    assert r"\author{Lluis Eriksson}" in tex
    for bad_author in ("Lluís", r"Llu\'is", r"Llu\'\i s", r"Llu\'{i}s"):
        assert bad_author not in tex, f"Forbidden accented author form found: {bad_author}"

    # 2. Zero forbidden dashes (--, em-dash, en-dash) in public prose
    for bad_dash in ("--", "\u2014", "\u2013"):
        assert bad_dash not in tex, f"Forbidden dash {bad_dash!r} found in main.tex"

    # 3. Zero speculative "remains open" claims and zero "axiom-free" Lean claims
    assert "remains open" not in tex.lower()
    assert "axiom-free" not in tex.lower()
    assert "no axioms" not in tex.lower()

    # 4. Canonical payload SHA-256 and Lean line count parity
    assert cert["sha256"] in tex, "CERT_SHA256 missing or mismatched in main.tex"
    assert f"{lean_lines} lines" in tex, f"Expected Lean line count '{lean_lines} lines' in main.tex"

    # 5. Context-anchored headline constant checks
    anchored_patterns = [
        (r"\\tau_\* := \\frac\{1\}\{\\sqrt\{2\}\} \+ \\frac\{1\}\{2\} \\approx " + re.escape(consts["tau_crit_6dp"])),
        (r"2\(\\sqrt\{2\}-1\) \\approx " + re.escape(consts["eta_sym_crit_pct_4dp"]) + r"\\%"),
        (r"1/\\sqrt\{2\} \\approx " + re.escape(consts["eta_one_sided_crit_pct_4dp"]) + r"\\%"),
        (r"12\\sqrt\{2\} \\approx " + re.escape(consts["J4_Phi4_6dp"])),
        (r"\\frac\{71\}\{6\}\\sqrt\{2\} \\approx " + re.escape(consts["J4_qubit_ub_6dp"])),
        (r"6 \+ 6\\sqrt\{2\} \\approx " + re.escape(consts["J4_degen_ub_6dp"])),
        (r"\\frac\{1\}\{6\}\\sqrt\{2\} \\approx " + re.escape(consts["J4_gap_6dp"])),
        (r"4\(\\sqrt\{6\} \+ \\sqrt\{3\}\) \\approx " + re.escape(consts["J4_qubit_exact_6dp"])),
    ]
    for pat in anchored_patterns:
        assert re.search(pat, tex) is not None, f"Context-anchored constant pattern not found: {pat}"

    # 6. Parse Table 1 (tab:mes_dim) — ALL 5 columns!
    t1_rows = extract_table_rows(tex, "tab:mes_dim")
    expected_t1 = hp["mes_table_d2_to_d10"]
    assert len(t1_rows) == len(expected_t1) == 9
    for row_cells, exp in zip(t1_rows, expected_t1):
        assert len(row_cells) == 5
        d_str = row_cells[0].strip("$").strip()
        fac_str = row_cells[1].strip("$").strip()
        exact_str = row_cells[2].strip("$").replace(" ", "")
        dec_str = row_cells[3].strip("$").strip()
        crit_str = row_cells[4].strip("$").strip()
        d_val = int(d_str)
        assert d_val == exp["d"]
        assert fac_str == exp["factor_2m_over_d"]
        assert exact_str == expected_t1_exact_latex(d_val), (
            f"Table 1 exact expr mismatch for d={d_val}: got {exact_str!r}, expected {expected_t1_exact_latex(d_val)!r}"
        )
        assert dec_str == exp["S_CH_6dp"]
        assert crit_str == "0"

    # 7. Parse Table 2 (tab:witnesses) — ALL 7 columns!
    t2_rows = extract_table_rows(tex, "tab:witnesses")
    expected_t2 = hp["witness_table"]
    assert len(t2_rows) == len(expected_t2) == 8
    for row_cells, exp in zip(t2_rows, expected_t2):
        assert len(row_cells) == 7
        tau_cell = row_cells[0].strip("$").replace(" ", "")
        eta_cell = row_cells[1].strip("$").replace(" ", "").replace(r"\%", "")
        r_cell = row_cells[2].strip("$").strip()
        c_ex_cell = row_cells[3].strip("$").strip()
        c_dec_cell = row_cells[4].strip("$").strip()
        s_ex_cell = row_cells[5].strip("$").strip()
        s_sci_cell = re.sub(r"\s+", " ", row_cells[6].strip("$").strip())
        assert tau_cell == f"({exp['tau_A']},{exp['tau_B']})", f"Mismatch {tau_cell}"
        assert eta_cell == f"({exp['eta_A_pct']},{exp['eta_B_pct']})", f"Mismatch {eta_cell}"
        assert r_cell == exp["r"]
        assert c_ex_cell == exp["concurrence"]
        assert c_dec_cell == exp["concurrence_6dp"]
        assert s_ex_cell == exp["S_exact"]
        assert s_sci_cell == exp["S_sci_4sig"], (
            f"Table 2 approx S mismatch for r={exp['r']}: got {s_sci_cell!r}, expected {exp['S_sci_4sig']!r}"
        )

    return len(t1_rows), len(t2_rows)


def main() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8")
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    hp_data = json.loads(HP_PATH.read_text(encoding="utf-8"))
    lean_lines = len(LEAN_PATH.read_text(encoding="utf-8").splitlines())
    n1, n2 = verify_tex_content(tex, cert, hp_data, lean_lines)
    print("TEX_PARITY_ALL_PASS")
    print(f"Verified Table 1 ({n1} rows x 5 cols), Table 2 ({n2} rows x 7 cols), 8 anchored constants, SHA-256, Lean {lean_lines} lines.")


if __name__ == "__main__":
    main()
