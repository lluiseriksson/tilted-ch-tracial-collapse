# Universal Tracial Collapse of Two-Setting Binary Bell Functionals and Resolution of the Liang-Vertesi-Brunner Conjecture

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`) and complete formal and computational verification suite resolving **Conjecture 1** of Y.-C. Liang, T. Vertesi, and N. Brunner (*Phys. Rev. A* **83**, 022108, 2011; `arXiv:1012.1513`) unconditionally across all finite-dimensional maximally entangled states $|\Phi_d^+\rangle$ ($d \ge 1$) and all tracial von Neumann algebras $(\mathcal{M}, \tau)$.

## Main Results

1. **Universal Tracial Collapse & Odd-Even Minkowski Shrinkage (Theorem 1):** For every linear $(2,2,2)$ Bell functional $B \in (\mathbb{R}^8)^*$ and every integer $d \ge 1$,
   $$h_{\mathcal{Q}_{\mathrm{tr}}}(B) = h_{\mathcal{Q}_{\mathrm{MES}}(2)}(B), \qquad h_{\mathcal{Q}_{\mathrm{MES}}(d)}(B) = \frac{2\lfloor d/2\rfloor}{d}\,h_{\mathcal{Q}_{\mathrm{MES}}(2)}(B) + \frac{d - 2\lfloor d/2\rfloor}{d}\,B_{\mathrm{LHV}}.$$
   Geometrically, $\operatorname{conv}(\mathcal{Q}_{\mathrm{MES}}(2m)) = \operatorname{conv}(\mathcal{Q}_{\mathrm{MES}}(2)) = \mathcal{Q}_{\mathrm{tr}}$ ($m \ge 1$) and $\operatorname{conv}(\mathcal{Q}_{\mathrm{MES}}(2m+1)) = \frac{2m}{2m+1}\operatorname{conv}(\mathcal{Q}_{\mathrm{MES}}(2)) + \frac{1}{2m+1}\mathcal{L}_{(2,2,2)}$ ($m \ge 0$).
2. **Resolution of LVB Conjecture 1 & Asymmetric Efficiency Frontier (Theorem 2):** For all $\tau_A, \tau_B \ge 1$ and $d \ge 1$,
   $$S^{(\tau_A,\tau_B)}_{\mathrm{MES}}(d) = \frac{2\lfloor d/2\rfloor}{d}\max\!\left(0,\;\frac{\sqrt{2}+1-\tau_A-\tau_B}{2}\right).$$
   No finite-dimensional maximally entangled state and no tracial von Neumann algebra violates $I_\tau \le 0$ for $\tau \ge \frac{1}{\sqrt{2}} + \frac{1}{2}$ (asymmetric detection-efficiency frontier $\eta_A^{-1} + \eta_B^{-1} < 1 + \sqrt{2}$).
3. **Four-Parameter Generalized Tilted CHSH Collapse (Theorem 3):** $I^{\mathrm{tr}}_{\vec{\alpha},\vec{\beta}} = \max(2\sqrt{2}, L(\vec{\alpha},\vec{\beta}))$ for all $(\alpha_0,\alpha_1,\beta_0,\beta_1) \in \mathbb{R}^4$.
4. **Exact Three-Phase Diagram & Rational Non-Maximality Witnesses (Theorem 4):** Explicit rational two-qubit family $|\psi_{r^2}\rangle$ ($r \in \mathbb{Q}_{>0}$) violating $S^{(\tau_A,\tau_B)} \le 0$ throughout Phase II ($1+\sqrt{2} \le \tau_A+\tau_B < 3$), with exact no-signaling conic saturation in Phase III ($\tau_A+\tau_B \ge 3$).
5. **Sharpness Beyond Two Settings (Proposition 5):** Four-setting XOR functional $J_4$ attaining $12\sqrt{2}$ on $|\Phi_4^+\rangle$ while bounded above by $\frac{71}{6}\sqrt{2}$ on $|\Phi_2^+\rangle$.

## Verification Layers & Scope

| Layer | Path | Scope & Guarantees |
|---|---|---|
| Pure-`Init` Lean 4.36.0 | `lean/TiltedCH.lean`, `lean/AuditAxioms.lean` | 815 lines, `-DwarningAsError=true`, 0 `sorry`/`admit`/`native_decide`, all 26 theorems verified with axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$ |
| Zero-Float Exact Verifier | `verify/verify_zero_float.py`, `verify/exact_certificate.json` | AST `(0,0,0)` float-free exact $\mathbb{Q}$ / $\mathbb{Q}(\sqrt{2})$ / $\mathbb{Q}(\sqrt{2})[i]$ verifier, SHA-256 locked |
| 50-Digit & Sanity Check | `verify/hp_check.py`, `verify/hp_summary.json` | Part A: 50-digit `mpmath` decimal verification; Part B: independent L-BFGS-B sanity check ($d=2..5$, non-proof) |
| Manuscript Parity & Tests | `verify/check_tex_parity.py`, `tests/test_suite.py` | Automated table/constant parser + 9 `pytest -W error` tests with adversarial negative controls |

## Quick Reproduction

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
pytest -W error -v
(cd lean && lake build && lake env lean AuditAxioms.lean)
python scripts/make_figures.py
python verify/check_tex_parity.py
```
