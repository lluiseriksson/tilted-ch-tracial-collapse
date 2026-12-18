"""
Pytest verification suite (run with `pytest -W error`) for:
  Universal Tracial Collapse of Two-Setting Binary Bell Functionals and
  Resolution of the Liang-Vertesi-Brunner Conjecture.
"""

from __future__ import annotations

import ast
import hashlib
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_zero_float_ast_strict_0_0_0() -> None:
    src = (REPO_ROOT / "verify" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Constant) and isinstance(n.value, float)
    ]
    float_calls = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    ]
    forbidden = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    bad_imports = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            for alias in n.names:
                if alias.name.split(".")[0] in forbidden:
                    bad_imports.append(alias.name)
        elif isinstance(n, ast.ImportFrom) and n.module:
            if n.module.split(".")[0] in forbidden:
                bad_imports.append(n.module)
    assert (len(float_lits), len(float_calls), len(bad_imports)) == (0, 0, 0)


def test_exact_certificate_integrity_and_sha256() -> None:
    cert_path = REPO_ROOT / "verify" / "exact_certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    recorded_hash = cert.pop("sha256")
    recomputed = hashlib.sha256(
        json.dumps(cert, sort_keys=True, indent=2).encode("utf-8")
    ).hexdigest()
    assert recorded_hash == recomputed
    assert cert["check1_deterministic_identity_vertices"] == 112
    assert cert["check2_4param_averaging_cases"] == 625
    assert len(cert["check3_all_dimension_mes_d2_to_d10"]) == 9
    assert len(cert["check4_rational_eberhard_witnesses"]) == 8
    assert cert["check5_ns_boundary_verified"] is True
    assert cert["check7_commutator_centrality_cases"] == 3


def test_qsqrt2_critical_thresholds() -> None:
    s2 = vzf.SQRT2
    one = vzf.ONE
    tau_crit = (one + s2) * vzf.QSqrt2(Fraction(1, 2))
    assert tau_crit + tau_crit == one + s2
    assert one + s2 < vzf.QSqrt2(3)
    assert vzf.QSqrt2(0, 2) < vzf.QSqrt2(3)
    # 80% detection efficiency (tau = 5/4) strictly exceeds LVB threshold
    assert vzf.QSqrt2(Fraction(5, 4)) > tau_crit
    # 85% detection efficiency (tau = 20/17) strictly lies below LVB threshold
    assert vzf.QSqrt2(Fraction(20, 17)) < tau_crit


def test_adversarial_odd_dimension_shrinkage_strict() -> None:
    cert = json.loads((REPO_ROOT / "verify" / "exact_certificate.json").read_text(encoding="utf-8"))
    rows = {r["d"]: r for r in cert["check3_all_dimension_mes_d2_to_d10"]}
    for d_even in (2, 4, 6, 8, 10):
        assert rows[d_even]["S_CH_exact"] == "(-1/2 + 1/2*sqrt(2))"
        assert rows[d_even]["S_crit_exact"] == "(0 + 0*sqrt(2))"
    for d_odd in (3, 5, 7, 9):
        m = d_odd // 2
        expected = f"(-{m}/{d_odd} + {m}/{d_odd}*sqrt(2))"
        assert rows[d_odd]["S_CH_exact"] == expected
        assert rows[d_odd]["S_crit_exact"] == "(0 + 0*sqrt(2))"
        # Strictly less than the even-dimension value
        assert Fraction(2 * m, d_odd) < Fraction(1, 1)


def test_adversarial_non_maximally_entangled_beats_lvb_frontier() -> None:
    """Negative control: non-maximally entangled state strictly violates LVB where MES gives 0."""
    # tau_A = tau_B = 5/4 > (1 + sqrt(2))/2, r = 1/2
    r = Fraction(1, 2)
    tau_A = Fraction(5, 4)
    tau_B = Fraction(5, 4)
    assert vzf.QSqrt2(tau_A + tau_B) > vzf.ONE + vzf.SQRT2
    S_eberhard = (r**4 / (1 + r**4)) * ((3 + r**2) / (1 + r**2) - tau_A - tau_B)
    assert S_eberhard == Fraction(1, 170)
    assert S_eberhard > 0


def test_adversarial_nosignaling_boundary_cannot_be_violated() -> None:
    """Negative control: no-signaling conic inequality blocks all violations for tau_A+tau_B >= 3."""
    for tau_A, tau_B in [
        (Fraction(3, 2), Fraction(3, 2)),
        (Fraction(2, 1), Fraction(1, 1)),
        (Fraction(1, 1), Fraction(2, 1)),
        (Fraction(7, 4), Fraction(5, 4)),
        (Fraction(5, 2), Fraction(3, 2)),
    ]:
        # Test PR-box (p00=p01=p10=1/2, p11=0, pA0=pB0=1/2)
        S_pr = Fraction(3, 2) - tau_A * Fraction(1, 2) - tau_B * Fraction(1, 2)
        assert S_pr <= 0
        # Test rational Eberhard family for any r > 0: (3+r^2)/(1+r^2) < 3 <= tau_A + tau_B
        for r in (Fraction(1, 10), Fraction(1, 3), Fraction(1, 2), Fraction(1, 1)):
            S_eb = (r**4 / (1 + r**4)) * ((3 + r**2) / (1 + r**2) - tau_A - tau_B)
            assert S_eb < 0


def test_adversarial_four_setting_sharpness_gap() -> None:
    """Negative control: relaxing two-setting hypothesis breaks d=2 collapse (Proposition 5)."""
    J4_Phi4 = vzf.QSqrt2(0, 12)
    J4_qubit_ub = vzf.QSqrt2(0, Fraction(71, 6))
    J4_degen_ub = vzf.QSqrt2(6, 6)
    assert J4_degen_ub < J4_qubit_ub
    assert J4_qubit_ub < J4_Phi4
    assert J4_Phi4 - J4_qubit_ub == vzf.QSqrt2(0, Fraction(1, 6))


def test_hp_summary_50digit_and_bfgs_sanity() -> None:
    mp.mp.dps = 60
    summary = json.loads((REPO_ROOT / "verify" / "hp_summary.json").read_text(encoding="utf-8"))
    hp = summary["part_a_50digit_mpmath"]
    assert hp["dps_verified"] == 50
    s2 = mp.sqrt(2)
    tau_crit = mp.mpf(hp["constants"]["tau_crit_50dp"])
    assert abs(tau_crit - (1 + s2) / 2) < mp.mpf("1e-48")
    eta_sym = mp.mpf(hp["constants"]["eta_sym_crit_50dp"])
    assert abs(eta_sym - 2 * (s2 - 1)) < mp.mpf("1e-48")
    for row in summary["part_b_independent_bfgs_sanity"]:
        assert row["bfgs_sanity"] <= row["exact_theorem2"] + 1e-8
        if row["exact_theorem2"] > 0:
            assert row["bfgs_sanity"] >= row["exact_theorem2"] - 1e-3


def test_lean_source_hygiene() -> None:
    lean_src = (REPO_ROOT / "lean" / "TiltedCH.lean").read_text(encoding="utf-8")
    # Strip comments before checking for forbidden tokens
    no_block = re.sub(r"/-.*?-/", "", lean_src, flags=re.DOTALL)
    no_line = re.sub(r"--.*", "", no_block)
    for forbidden_tok in ("sorry", "admit", "native_decide"):
        assert re.search(rf"\b{forbidden_tok}\b", no_line) is None, f"Found {forbidden_tok}"
    assert re.search(r"^\s*axiom\s+", no_line, flags=re.MULTILINE) is None


def test_parity_rejects_corrupted_table1_exact_expression() -> None:
    """Deliberate negative control: tampering Table 1 exact Q(sqrt(2)) cell must fail parity."""
    import check_tex_parity as ctp

    tex = (REPO_ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    cert = json.loads((REPO_ROOT / "verify" / "exact_certificate.json").read_text(encoding="utf-8"))
    hp_data = json.loads((REPO_ROOT / "verify" / "hp_summary.json").read_text(encoding="utf-8"))
    lean_lines = len((REPO_ROOT / "lean" / "TiltedCH.lean").read_text(encoding="utf-8").splitlines())
    corrupted = tex.replace(r"2(\sqrt{2}-1)/5", r"999(\sqrt{2}-1)/5", 1)
    assert corrupted != tex
    with pytest.raises(AssertionError):
        ctp.verify_tex_content(corrupted, cert, hp_data, lean_lines)


def test_parity_rejects_corrupted_table2_scientific_exponent() -> None:
    """Deliberate negative control: tampering Table 2 approximate S exponent must fail parity."""
    import check_tex_parity as ctp

    tex = (REPO_ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    cert = json.loads((REPO_ROOT / "verify" / "exact_certificate.json").read_text(encoding="utf-8"))
    hp_data = json.loads((REPO_ROOT / "verify" / "hp_summary.json").read_text(encoding="utf-8"))
    lean_lines = len((REPO_ROOT / "lean" / "TiltedCH.lean").read_text(encoding="utf-8").splitlines())
    corrupted = tex.replace(r"1.980 \times 10^{-8}", r"1.980 \times 10^{-9}", 1)
    assert corrupted != tex
    with pytest.raises(AssertionError):
        ctp.verify_tex_content(corrupted, cert, hp_data, lean_lines)
