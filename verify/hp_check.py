#!/usr/bin/env python3
"""
High-precision (50-digit mpmath) numerical verification + independent
unconstrained BFGS numerical sanity check on |Phi_d^+> for d = 2, 3, 4, 5.

Coverage declaration:
  1. Part A (50-digit mpmath): computes and verifies all decimal approximations
     of algebraic constants cited in the manuscript to 50 decimal digits, and
     cross-checks them against verify/exact_certificate.json.
  2. Part B (independent numerical sanity check): runs multi-start L-BFGS-B
     optimization over general finite-dimensional observables on |Phi_d^+>
     for d in {2, 3, 4, 5} at representative (tau_A, tau_B) values to confirm
     empirical agreement with Theorem 2. Part B is strictly an independent
     numerical sanity check and is NOT part of the mathematical proof.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path
import mpmath as mp
import numpy as np
from scipy.optimize import minimize

mp.mp.dps = 60  # working precision 60 digits; report/verify 50 digits


def round_fixed(x: mp.mpf, places: int) -> str:
    """Round 60-digit mpf to exact fixed decimal places without Python float conversion."""
    scale = mp.mpf(10) ** places
    neg = x < 0
    ax = abs(x)
    scaled = int(mp.nint(ax * scale))
    int_part, frac_part = divmod(scaled, 10 ** places)
    sign = "-" if neg and scaled != 0 else ""
    return f"{sign}{int_part}.{frac_part:0{places}d}"


def round_sci_4sig(x: mp.mpf) -> str:
    """Format positive mpf as 'a.bcd \\times 10^{-k}' matching Table 2 via pure mpmath."""
    assert x > 0
    exp = int(mp.floor(mp.log10(x)))
    mant = x * (mp.mpf(10) ** (-exp))
    m_scaled = int(mp.nint(mant * 1000))
    if m_scaled == 10000:
        m_scaled = 1000
        exp += 1
    d0, rem = divmod(m_scaled, 1000)
    return f"{d0}.{rem:03d} \\times 10^{{{exp}}}"


def fmt(x: mp.mpf, digits: int = 12) -> str:
    return mp.nstr(x, digits)


def parse_qsqrt2_str(s: str) -> mp.mpf:
    """Parse strings like '(-1/2 + 1/2*sqrt(2))' into 60-digit mpf."""
    t = s.strip()
    assert t.startswith("(") and t.endswith(")")
    t = t[1:-1]
    if " + " in t:
        a_str, b_part = t.split(" + ")
        sign = 1
    elif " - " in t:
        a_str, b_part = t.split(" - ")
        sign = -1
    else:
        raise ValueError(f"Unexpected QSqrt2 format: {s}")
    assert b_part.endswith("*sqrt(2)")
    b_str = b_part[:-8]
    a_fr = Fraction(a_str)
    b_fr = Fraction(b_str) * sign
    return mp.mpf(a_fr.numerator) / mp.mpf(a_fr.denominator) + (
        mp.mpf(b_fr.numerator) / mp.mpf(b_fr.denominator)
    ) * mp.sqrt(2)


def part_a_high_precision() -> dict:
    s2 = mp.sqrt(2)
    tau_crit = mp.mpf(1) / 2 + 1 / s2  # (1 + sqrt(2))/2
    tau_sum_crit = 1 + s2              # 1 + sqrt(2)
    eta_sym_crit = 1 / tau_crit        # 2*(sqrt(2) - 1)
    eta_one_sided_crit = 1 / s2        # 1/sqrt(2)
    eta_eberhard_sym = mp.mpf(2) / 3
    eta_eberhard_one = mp.mpf(1) / 2
    tsirelson = 2 * s2
    ch_even = (s2 - 1) / 2

    # Check identities to 50 digits
    tol = mp.mpf("1e-50")
    assert abs(eta_sym_crit - 2 * (s2 - 1)) < tol
    assert abs(1 / eta_sym_crit + 1 / eta_sym_crit - tau_sum_crit) < tol
    assert abs(1 / eta_one_sided_crit + 1 - tau_sum_crit) < tol
    assert abs(tau_crit - tau_sum_crit / 2) < tol

    # Cross-check exact_certificate.json
    cert_path = Path(__file__).resolve().parent / "exact_certificate.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    mes_table = []
    for row in cert["check3_all_dimension_mes_d2_to_d10"]:
        d = row["d"]
        m = d // 2
        expected = mp.mpf(2 * m) / mp.mpf(d) * ch_even
        parsed = parse_qsqrt2_str(row["S_CH_exact"])
        assert abs(expected - parsed) < tol
        mes_table.append({
            "d": d,
            "factor_2m_over_d": f"{2 * m}/{d}",
            "S_CH_10dp": mp.nstr(expected, 10),
            "S_CH_6dp": round_fixed(expected, 6),
            "S_CH_50dp": mp.nstr(expected, 50),
        })

    # Witness decimals
    witness_table = []
    for row in cert["check4_rational_eberhard_witnesses"]:
        s_fr = Fraction(row["S_exact"])
        c_fr = Fraction(row["concurrence"])
        s_val = mp.mpf(s_fr.numerator) / mp.mpf(s_fr.denominator)
        c_val = mp.mpf(c_fr.numerator) / mp.mpf(c_fr.denominator)
        tA = Fraction(row["tau_A"])
        tB = Fraction(row["tau_B"])
        etaA = mp.mpf(tB.denominator) / mp.mpf(tB.numerator)  # tau_B = 1/eta_A
        etaB = mp.mpf(tA.denominator) / mp.mpf(tA.numerator)  # tau_A = 1/eta_B
        witness_table.append({
            "r": row["r"],
            "tau_A": row["tau_A"],
            "tau_B": row["tau_B"],
            "eta_A_pct": round_fixed(100 * etaA, 2),
            "eta_B_pct": round_fixed(100 * etaB, 2),
            "concurrence": row["concurrence"],
            "concurrence_6dp": round_fixed(c_val, 6),
            "S_exact": row["S_exact"],
            "S_10sig": mp.nstr(s_val, 10),
            "S_sci_4sig": round_sci_4sig(s_val),
        })

    # Proposition 5 constants
    J4_Phi4 = 12 * s2
    J4_qubit_ub = mp.mpf(71) / 6 * s2
    J4_degen_ub = 6 + 6 * s2
    J4_gap = J4_Phi4 - J4_qubit_ub
    J4_qubit_exact = 4 * (mp.sqrt(6) + mp.sqrt(3))
    J4_exact_gap = J4_Phi4 - J4_qubit_exact
    assert abs(J4_Phi4 - parse_qsqrt2_str(cert["check6_prop5_J4_Phi4"])) < tol
    assert abs(J4_qubit_ub - parse_qsqrt2_str(cert["check6_prop5_qubit_ub"])) < tol
    assert abs(J4_gap - parse_qsqrt2_str(cert["check6_prop5_gap"])) < tol
    assert J4_degen_ub < J4_qubit_exact < J4_qubit_ub < J4_Phi4

    # Verify Proposition 5 continuous inequality on 1001 points (sanity check only;
    # algebraic proof is exact via (2 - t^2 + t^4/16)^2 - 4(1-t^2) = t^4(320-32t^2+t^4)/256 >= 0)
    for k in range(1001):
        t = mp.mpf(k) / 1000
        lhs = (2 - t * t / 4) ** 2
        rhs = 2 + 2 * mp.sqrt(1 - t * t)
        assert lhs >= rhs - mp.mpf("1e-55")

    return {
        "dps_verified": 50,
        "constants": {
            "tau_crit_50dp": mp.nstr(tau_crit, 50),
            "tau_crit_6dp": round_fixed(tau_crit, 6),
            "tau_sum_crit_50dp": mp.nstr(tau_sum_crit, 50),
            "tau_sum_crit_6dp": round_fixed(tau_sum_crit, 6),
            "eta_sym_crit_50dp": mp.nstr(eta_sym_crit, 50),
            "eta_sym_crit_pct_4dp": round_fixed(100 * eta_sym_crit, 4),
            "eta_one_sided_crit_50dp": mp.nstr(eta_one_sided_crit, 50),
            "eta_one_sided_crit_pct_4dp": round_fixed(100 * eta_one_sided_crit, 4),
            "eta_eberhard_sym_pct_4dp": round_fixed(100 * eta_eberhard_sym, 4),
            "eta_eberhard_one_pct_4dp": round_fixed(100 * eta_eberhard_one, 4),
            "tsirelson_50dp": mp.nstr(tsirelson, 50),
            "tsirelson_6dp": round_fixed(tsirelson, 6),
            "S_CH_even_50dp": mp.nstr(ch_even, 50),
            "S_CH_even_6dp": round_fixed(ch_even, 6),
            "J4_Phi4_6dp": round_fixed(J4_Phi4, 6),
            "J4_qubit_ub_6dp": round_fixed(J4_qubit_ub, 6),
            "J4_degen_ub_6dp": round_fixed(J4_degen_ub, 6),
            "J4_gap_6dp": round_fixed(J4_gap, 6),
            "J4_qubit_exact_6dp": round_fixed(J4_qubit_exact, 6),
            "J4_exact_gap_6dp": round_fixed(J4_exact_gap, 6),
        },
        "mes_table_d2_to_d10": mes_table,
        "witness_table": witness_table,
    }


def _hermitian_contraction(params: np.ndarray, d: int) -> np.ndarray:
    """Map real vector of length d^2 to Hermitian matrix in [-I, I] via spectral tanh."""
    M = params.reshape(d, d)
    H = np.triu(M) + np.triu(M, 1).T + 1j * (np.tril(M, -1) - np.tril(M, -1).T)
    w, v = np.linalg.eigh(H)
    return (v * np.tanh(w)) @ v.conj().T


def _max_S_numerical(d: int, tau_A: float, tau_B: float, n_restarts: int = 8, seed: int = 134) -> float:
    """
    Independent numerical sanity check: maximize
      S(Y0, Y1) = (1/(4d)) [ ||Y0+Y1+2(1-tau_A)I||_1 + ||Y0-Y1||_1 + 2(1-tau_B) Tr(Y0) + d*(2-2*tau_A-2*tau_B) ]
    over Hermitian contractions Y0, Y1 in [-I, I] on C^d.
    (Eliminating X0, X1 via trace norm is exact; we optimize freely over full complex Hermitian Y0, Y1.)
    """
    rng = np.random.default_rng(seed + 100 * d + int(round(1000 * (tau_A + tau_B))))
    I_d = np.eye(d, dtype=np.complex128)
    best = 0.0  # trivial strategy Y0=Y1=-I gives S=0

    def neg_obj(x: np.ndarray) -> float:
        Y0 = _hermitian_contraction(x[: d * d], d)
        Y1 = _hermitian_contraction(x[d * d :], d)
        H0 = Y0 + Y1 + 2.0 * (1.0 - tau_A) * I_d
        H1 = Y0 - Y1
        tn0 = float(np.sum(np.abs(np.linalg.eigvalsh(H0))))
        tn1 = float(np.sum(np.abs(np.linalg.eigvalsh(H1))))
        trY0 = float(np.real(np.trace(Y0)))
        val = (tn0 + tn1 + 2.0 * (1.0 - tau_B) * trY0 + d * (2.0 - 2.0 * tau_A - 2.0 * tau_B)) / (4.0 * d)
        return -val

    for _ in range(n_restarts):
        x0 = rng.normal(scale=1.5, size=2 * d * d)
        res = minimize(neg_obj, x0, method="L-BFGS-B", options={"maxiter": 250, "ftol": 1e-12})
        best = max(best, -float(res.fun))
    return best


def part_b_numerical_sanity() -> list[dict]:
    cases = [
        (2, 1.0, 1.0),
        (3, 1.0, 1.0),
        (4, 1.0, 1.0),
        (5, 1.0, 1.0),
        (3, 1.1, 1.1),
        (4, 1.1, 1.1),
        (5, 1.1, 1.1),
        (3, 1.25, 1.25),
        (4, 1.25, 1.25),
        (5, 1.25, 1.25),
        (3, 1.2, 1.0),
        (5, 1.5, 1.0),
    ]
    out = []
    s2 = float(np.sqrt(2.0))
    for d, tA, tB in cases:
        m = d // 2
        exact = (2.0 * m / d) * max(0.0, (s2 + 1.0 - tA - tB) / 2.0)
        num = _max_S_numerical(d, tA, tB, n_restarts=8)
        # Must never exceed exact bound (up to 1e-9 float64 tolerance)
        assert num <= exact + 1e-9, f"Exceeded exact bound for d={d}, tA={tA}, tB={tB}: {num} > {exact}"
        # And when positive, L-BFGS-B should get close (within 1e-3; note odd/non-smooth points)
        if exact > 0:
            assert num >= exact - 1e-3, f"Optimizer far below exact for d={d}, tA={tA}, tB={tB}: {num} vs {exact}"
        out.append({
            "d": d,
            "tau_A": tA,
            "tau_B": tB,
            "exact_theorem2": round(exact, 10),
            "bfgs_sanity": round(num, 10),
            "diff": round(num - exact, 12),
        })
    return out


def main() -> None:
    hp = part_a_high_precision()
    sanity = part_b_numerical_sanity()
    summary = {
        "part_a_50digit_mpmath": hp,
        "part_b_independent_bfgs_sanity": sanity,
    }
    out_path = Path(__file__).resolve().parent / "hp_summary.json"
    out_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
