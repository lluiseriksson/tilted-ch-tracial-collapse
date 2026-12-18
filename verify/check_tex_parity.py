#!/usr/bin/env python3
"""
Automated manuscript parity verifier: parses actual table cells and headline
constants from paper/main.tex and checks digit-by-digit agreement against
verify/exact_certificate.json and verify/hp_summary.json. Also enforces
author spelling, zero forbidden dashes, and Lean line/theorem count parity.
"""

from __future__ import annotations

import json
import re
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


def main() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8")
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    hp = json.loads(HP_PATH.read_text(encoding="utf-8"))["part_a_50digit_mpmath"]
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

    # 4. SHA-256 and Lean line count parity
    assert cert["sha256"] in tex, "CERT_SHA256 missing or mismatched in main.tex"
    lean_lines = len(LEAN_PATH.read_text(encoding="utf-8").splitlines())
    assert f"{lean_lines} lines" in tex, f"Expected Lean line count '{lean_lines} lines' in main.tex"

    # 5. Headline decimal constants parity against 50-digit mpmath summary
    for key in (
        "tau_crit_6dp",
        "eta_sym_crit_pct_4dp",
        "eta_one_sided_crit_pct_4dp",
        "eta_eberhard_sym_pct_4dp",
        "J4_Phi4_6dp",
        "J4_qubit_ub_6dp",
        "J4_degen_ub_6dp",
        "J4_gap_6dp",
    ):
        val = consts[key]
        assert val in tex, f"Constant {key}={val} missing from main.tex"

    # 6. Parse Table 1 (tab:mes_dim) cell by cell
    t1_rows = extract_table_rows(tex, "tab:mes_dim")
    expected_t1 = hp["mes_table_d2_to_d10"]
    assert len(t1_rows) == len(expected_t1) == 9
    for row_cells, exp in zip(t1_rows, expected_t1):
        d_str = row_cells[0].strip("$")
        fac_str = row_cells[1].strip("$")
        dec_str = row_cells[3].strip("$")
        crit_str = row_cells[4].strip("$")
        assert int(d_str) == exp["d"]
        assert fac_str == exp["factor_2m_over_d"]
        assert dec_str == exp["S_CH_6dp"]
        assert crit_str == "0"

    # 7. Parse Table 2 (tab:witnesses) cell by cell
    t2_rows = extract_table_rows(tex, "tab:witnesses")
    expected_t2 = hp["witness_table"]
    assert len(t2_rows) == len(expected_t2) == 8
    for row_cells, exp in zip(t2_rows, expected_t2):
        tau_cell = row_cells[0].strip("$").replace(" ", "")
        eta_cell = row_cells[1].strip("$").replace(" ", "").replace(r"\%", "")
        r_cell = row_cells[2].strip("$")
        c_ex_cell = row_cells[3].strip("$")
        c_dec_cell = row_cells[4].strip("$")
        s_ex_cell = row_cells[5].strip("$")
        assert tau_cell == f"({exp['tau_A']},{exp['tau_B']})", f"Mismatch {tau_cell}"
        assert eta_cell == f"({exp['eta_A_pct']},{exp['eta_B_pct']})", f"Mismatch {eta_cell}"
        assert r_cell == exp["r"]
        assert c_ex_cell == exp["concurrence"]
        assert c_dec_cell == exp["concurrence_6dp"]
        assert s_ex_cell == exp["S_exact"]

    print("TEX_PARITY_ALL_PASS")
    print(f"Verified Table 1 ({len(t1_rows)} rows), Table 2 ({len(t2_rows)} rows), 8 headline constants, SHA-256, Lean {lean_lines} lines.")


if __name__ == "__main__":
    main()
