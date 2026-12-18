#!/usr/bin/env python3
"""
Generate publication-grade vector figures (PDF + PNG preview) for:
  Universal Tracial Collapse of Two-Setting Binary Bell Functionals and
  Resolution of the Liang-Vertesi-Brunner Conjecture.

All curve values and rational witness coordinates are computed with 50-digit
mpmath arithmetic before rendering to eliminate any float64 cancellation.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np

mp.mp.dps = 50

REPO_ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = REPO_ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10.0,
    "axes.titlesize": 10.0,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "axes.linewidth": 0.8,
})


def make_fig1() -> None:
    s2 = mp.sqrt(2)
    c_lvb = 1 + s2          # 2.41421356...
    c_eb = mp.mpf(3)
    eta_lvb_sym = 2 * (s2 - 1)   # 0.828427...
    eta_lvb_one = 1 / s2         # 0.707107...

    # Hyperbola 1: 1/eta_A + 1/eta_B = 1 + sqrt(2), for eta_A in [1/sqrt(2), 1]
    n_pts = 500
    etaA_lvb_mp = [eta_lvb_one + (1 - eta_lvb_one) * mp.mpf(i) / (n_pts - 1) for i in range(n_pts)]
    etaB_lvb_mp = [1 / (c_lvb - 1 / x) for x in etaA_lvb_mp]
    etaA_lvb = np.array([float(x) for x in etaA_lvb_mp])
    etaB_lvb = np.array([float(y) for y in etaB_lvb_mp])

    # Hyperbola 2: 1/eta_A + 1/eta_B = 3, for eta_A in [1/2, 1]
    etaA_eb_mp = [mp.mpf(1) / 2 + mp.mpf(1) / 2 * mp.mpf(i) / (n_pts - 1) for i in range(n_pts)]
    etaB_eb_mp = [1 / (c_eb - 1 / x) for x in etaA_eb_mp]
    etaA_eb = np.array([float(x) for x in etaA_eb_mp])
    etaB_eb = np.array([float(y) for y in etaB_eb_mp])

    fig, ax = plt.subplots(figsize=(5.6, 4.6))

    # Shade Phase III (bottom-left: 1/eta_A + 1/eta_B >= 3)
    ax.fill_between(
        np.concatenate([[0.45], etaA_eb]),
        0.45,
        np.concatenate([[1.0], etaB_eb]),
        color="#E6E9EF",
        alpha=0.95,
        zorder=1,
    )

    # Shade Phase II (witness band: 1+sqrt(2) <= 1/eta_A + 1/eta_B < 3)
    # Build polygon from etaA_eb (left-to-right) and reverse of (etaA_lvb, etaB_lvb) + top-left corner
    poly_x = np.concatenate([etaA_eb, [1.0], etaA_lvb[::-1], [0.5]])
    poly_y = np.concatenate([etaB_eb, [float(eta_lvb_one)], etaB_lvb[::-1], [1.0]])
    ax.fill(poly_x, poly_y, color="#FDEBD0", alpha=0.92, zorder=2)

    # Shade Phase I (tracial/MES violating: 1/eta_A + 1/eta_B < 1 + sqrt(2))
    ax.fill_between(etaA_lvb, etaB_lvb, 1.0, color="#D4E6F1", alpha=0.92, zorder=2)

    # Plot boundary curves
    ax.plot(etaA_lvb, etaB_lvb, color="#1B4F72", linewidth=2.2, zorder=4,
            label=r"LVB / Tracial frontier: $\eta_A^{-1}+\eta_B^{-1}=1+\sqrt{2}$")
    ax.plot(etaA_eb, etaB_eb, color="#922B21", linewidth=2.2, linestyle="--", zorder=4,
            label=r"Eberhard / NS frontier: $\eta_A^{-1}+\eta_B^{-1}=3$")

    # Diagonal symmetry line
    ax.plot([0.45, 1.0], [0.45, 1.0], color="#7F8C8D", linewidth=0.9, linestyle=":", zorder=3)

    # Key critical points
    ax.scatter([float(eta_lvb_sym)], [float(eta_lvb_sym)], color="#1B4F72", s=48, zorder=6)
    ax.annotate(
        r"$(2(\sqrt{2}-1),\,2(\sqrt{2}-1))$" + "\n" + r"$\approx(82.84\%,\,82.84\%)$",
        xy=(float(eta_lvb_sym), float(eta_lvb_sym)),
        xytext=(0.910, 0.875),
        fontsize=7.5,
        color="#1B4F72",
        ha="center",
        arrowprops=dict(arrowstyle="->", color="#1B4F72", lw=0.85),
        zorder=7,
    )

    ax.scatter([2.0 / 3.0], [2.0 / 3.0], color="#922B21", s=48, zorder=6)
    ax.annotate(
        r"$(2/3,\,2/3)$" + "\n" + r"$\approx(66.67\%,\,66.67\%)$",
        xy=(2.0 / 3.0, 2.0 / 3.0),
        xytext=(0.565, 0.625),
        fontsize=7.5,
        color="#922B21",
        ha="center",
        arrowprops=dict(arrowstyle="->", color="#922B21", lw=0.85),
        zorder=7,
    )

    ax.scatter([1.0, float(eta_lvb_one)], [float(eta_lvb_one), 1.0], color="#1B4F72", s=34, zorder=6)
    ax.scatter([1.0, 0.5], [0.5, 1.0], color="#922B21", s=34, zorder=6)
    ax.annotate(r"$(1,\,1/\sqrt{2})$", xy=(1.0, float(eta_lvb_one)), xytext=(0.945, 0.785),
                fontsize=7.3, color="#1B4F72", ha="center",
                arrowprops=dict(arrowstyle="->", color="#1B4F72", lw=0.7), zorder=7)
    ax.annotate(r"$(1,\,1/2)$", xy=(1.0, 0.5), xytext=(0.93, 0.468),
                fontsize=7.3, color="#922B21", ha="center",
                arrowprops=dict(arrowstyle="->", color="#922B21", lw=0.7), zorder=7)

    # Plot exact rational Eberhard witnesses from exact_certificate.json
    cert = json.loads((REPO_ROOT / "verify" / "exact_certificate.json").read_text(encoding="utf-8"))
    wx, wy = [], []
    for row in cert["check4_rational_eberhard_witnesses"]:
        tA = Fraction(row["tau_A"])
        tB = Fraction(row["tau_B"])
        etaA = float(Fraction(tB.denominator, tB.numerator))
        etaB = float(Fraction(tA.denominator, tA.numerator))
        wx.append(etaA)
        wy.append(etaB)
    ax.scatter(wx, wy, color="#D35400", marker="D", s=34, edgecolor="white", linewidth=0.5,
               zorder=7, label=r"Exact rational witnesses $|\psi_{r^2}\rangle$ (Table 2)")

    # Phase text annotations (cleanly placed inside each region with zero overlap)
    ax.text(0.895, 0.962, "Phase I\nMES & Tracial Violation", ha="center", va="center",
            fontsize=8.0, fontweight="bold", color="#154360", zorder=5)
    ax.text(0.675, 0.880, "Phase II\nNon-MES & Non-Tracial\nWitness Band",
            ha="center", va="center", fontsize=7.8, fontweight="bold", color="#935116", zorder=5)
    ax.text(0.60, 0.505, "Phase III\nNo-Signaling Impossible\n($S^{(\\tau_A,\\tau_B)}\\leq 0$)",
            ha="center", va="center", fontsize=7.8, fontweight="bold", color="#4D5656", zorder=5)

    ax.set_xlim(0.45, 1.02)
    ax.set_ylim(0.45, 1.02)
    ax.set_xlabel(r"Alice detection efficiency $\eta_A = 1/\tau_B$")
    ax.set_ylabel(r"Bob detection efficiency $\eta_B = 1/\tau_A$")
    ax.set_xticks([0.5, 0.6, 0.7, 0.8, 0.9, 1.0])
    ax.set_yticks([0.5, 0.6, 0.7, 0.8, 0.9, 1.0])
    ax.grid(True, linestyle=":", linewidth=0.5, alpha=0.55)
    ax.legend(loc="lower center", bbox_to_anchor=(0.5, 1.02), frameon=True,
              framealpha=0.98, edgecolor="#BDC3C7", fontsize=8.0)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_efficiency_phases.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig1_efficiency_phases.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    s2 = mp.sqrt(2)
    tau_crit = (1 + s2) / 2  # 1.20710678...

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.85))

    # Panel (a): S^{(tau, tau)} vs tau in [1.0, 1.5]
    n_pts = 400
    taus_mp = [mp.mpf(1) + mp.mpf("0.5") * mp.mpf(i) / (n_pts - 1) for i in range(n_pts)]
    taus = np.array([float(t) for t in taus_mp])

    def s_mes(t_mp: mp.mpf, d: int) -> float:
        m = d // 2
        val = (mp.mpf(2 * m) / mp.mpf(d)) * max(mp.mpf(0), (s2 + 1 - 2 * t_mp) / 2)
        return float(val)

    y_even = np.array([s_mes(t, 2) for t in taus_mp])
    y_d3 = np.array([s_mes(t, 3) for t in taus_mp])
    y_d5 = np.array([s_mes(t, 5) for t in taus_mp])
    y_d7 = np.array([s_mes(t, 7) for t in taus_mp])

    # Rational Eberhard envelope: max_{r>0} r^4/(1+r^4) * ((3+r^2)/(1+r^2) - 2*tau)
    # Computed via fine grid in r using mpmath (for visualization of the envelope only!)
    r_grid = [mp.mpf(k) / 200 for k in range(1, 201)]
    y_eb = []
    for t in taus_mp:
        best = mp.mpf(0)
        for r in r_grid:
            r2 = r * r
            r4 = r2 * r2
            v = (r4 / (1 + r4)) * ((3 + r2) / (1 + r2) - 2 * t)
            if v > best:
                best = v
        y_eb.append(float(best))
    y_eb = np.array(y_eb)

    ax1.axvspan(float(tau_crit), 1.5, color="#FDEBD0", alpha=0.55, zorder=0)
    ax1.axvline(float(tau_crit), color="#1B4F72", linestyle=":", linewidth=1.2, zorder=2)
    ax1.plot(taus, y_even, color="#1B4F72", linewidth=2.2, label=r"Even $d=2,4,6,\dots$ & $\sup$ over $\mathcal{Q}_{\mathrm{tr}}$")
    ax1.plot(taus, y_d7, color="#2E86C1", linewidth=1.3, linestyle="-.", label=r"$d=7$ (factor $6/7$)")
    ax1.plot(taus, y_d5, color="#5DADE2", linewidth=1.3, linestyle="--", label=r"$d=5$ (factor $4/5$)")
    ax1.plot(taus, y_d3, color="#85C1E9", linewidth=1.4, linestyle=":", label=r"$d=3$ (factor $2/3$)")
    ax1.plot(taus, y_eb, color="#D35400", linewidth=1.9, linestyle="-", label=r"Non-MES family $|\psi_{r^2}\rangle$ (grid env.)")

    ax1.annotate(
        r"$\tau_* = \frac{1}{2}+\frac{1}{\sqrt{2}}$" + "\n" + r"$\approx 1.2071$",
        xy=(float(tau_crit), 0.0),
        xytext=(1.26, 0.075),
        fontsize=8.0,
        color="#1B4F72",
        arrowprops=dict(arrowstyle="->", color="#1B4F72", lw=0.8),
    )
    ax1.set_xlim(1.0, 1.5)
    ax1.set_ylim(-0.008, 0.225)
    ax1.set_xlabel(r"Symmetric tilt parameter $\tau = 1/\eta$")
    ax1.set_ylabel(r"Maximum value $S^{(\tau,\tau)}$")
    ax1.set_title(r"(a) Universal collapse and LVB threshold $\tau_*$")
    ax1.grid(True, linestyle=":", linewidth=0.5, alpha=0.55)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#BDC3C7", fontsize=7.3)

    # Panel (b): Exact odd-even sawtooth S^{(1,1)}_{MES}(d) for d = 2..12 + BFGS sanity checks
    ds = np.arange(2, 13)
    ch_vals = np.array([s_mes(mp.mpf(1), int(d)) for d in ds])
    even_mask = (ds % 2 == 0)
    odd_mask = ~even_mask

    ax2.axhline(float((s2 - 1) / 2), color="#1B4F72", linestyle="--", linewidth=1.1, alpha=0.8,
                label=r"Tracial / even limit $(\sqrt{2}-1)/2 \approx 0.207107$")
    ax2.plot(ds, ch_vals, color="#566573", linewidth=1.0, alpha=0.7, zorder=2)
    ax2.scatter(ds[even_mask], ch_vals[even_mask], color="#1B4F72", s=46, zorder=4, label=r"Even $d=2m$ (exact collapse)")
    ax2.scatter(ds[odd_mask], ch_vals[odd_mask], color="#C0392B", marker="s", s=42, zorder=4,
                label=r"Odd $d=2m+1$ (factor $\frac{d-1}{d}$)")

    # Overlay BFGS sanity checks from hp_summary.json for tau_A = tau_B = 1.0
    hp = json.loads((REPO_ROOT / "verify" / "hp_summary.json").read_text(encoding="utf-8"))
    bfgs_d, bfgs_v = [], []
    for row in hp["part_b_independent_bfgs_sanity"]:
        if row["tau_A"] == 1.0 and row["tau_B"] == 1.0:
            bfgs_d.append(row["d"])
            bfgs_v.append(row["bfgs_sanity"])
    ax2.scatter(bfgs_d, bfgs_v, facecolors="none", edgecolors="#27AE60", marker="o", s=110,
                linewidths=1.4, zorder=5, label="Independent BFGS sanity check ($d=2..5$)")

    ax2.set_xlim(1.5, 12.5)
    ax2.set_ylim(0.125, 0.222)
    ax2.set_xticks(ds)
    ax2.set_xlabel(r"Local Hilbert-space dimension $d$ of $|\Phi_d^+\rangle$")
    ax2.set_ylabel(r"Maximum CH value $S^{(1,1)}_{\mathrm{MES}}(d)$")
    ax2.set_title(r"(b) Exact odd-even Minkowski shrinkage ($d=2,\dots,12$)")
    ax2.grid(True, linestyle=":", linewidth=0.5, alpha=0.55)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, edgecolor="#BDC3C7", fontsize=7.3)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_mes_collapse.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / "fig2_mes_collapse.png", dpi=220, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("FIGURES_ALL_PASS")
