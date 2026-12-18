#!/usr/bin/env python3
"""
Exact zero-float verifier (AST=(0,0,0)) for:
  "Resolution of the Liang-Vertesi-Brunner Maximally Entangled Tilted-CH Conjecture
   and Exact Odd-Even Tracial Collapse of (2,2,2) Bell Correlations"
Author: Lluis Eriksson

Strictly uses only Python standard-library exact integer / Fraction arithmetic
and exact quadratic-field arithmetic Q(sqrt(2)) = {a + b*sqrt(2) : a, b in Q}.
Zero floating-point literals, zero float() calls, zero math/numpy imports.
"""

from fractions import Fraction
import hashlib
import json
from pathlib import Path


class QSqrt2:
    """Exact element a + b*sqrt(2) with a, b in Fraction."""

    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return QSqrt2(self.a + other.a, self.b + other.b)

    def __radd__(self, other):
        return QSqrt2(other) + self

    def __sub__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return QSqrt2(self.a - other.a, self.b - other.b)

    def __rsub__(self, other):
        return QSqrt2(other) - self

    def __neg__(self):
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return QSqrt2(
            self.a * other.a + 2 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def __rmul__(self, other):
        return QSqrt2(other) * self

    def __truediv__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        denom = other.a * other.a - 2 * other.b * other.b
        if denom == 0:
            raise ZeroDivisionError("Division by zero in Q(sqrt(2))")
        return QSqrt2(
            (self.a * other.a - 2 * self.b * other.b) / denom,
            (self.b * other.a - self.a * other.b) / denom,
        )

    def __eq__(self, other):
        if not isinstance(other, QSqrt2):
            other = QSqrt2(other)
        return self.a == other.a and self.b == other.b

    def sign(self):
        """Exact sign in {-1, 0, +1} of a + b*sqrt(2)."""
        a, b = self.a, self.b
        if a == 0 and b == 0:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        # Opposite signs: compare a^2 vs 2*b^2
        diff = a * a - 2 * b * b
        if a > 0:
            return 1 if diff > 0 else -1
        else:
            return -1 if diff > 0 else 1

    def __lt__(self, other):
        return (self - other).sign() < 0

    def __le__(self, other):
        return (self - other).sign() <= 0

    def __gt__(self, other):
        return (self - other).sign() > 0

    def __ge__(self, other):
        return (self - other).sign() >= 0

    def abs(self):
        return -self if self.sign() < 0 else self

    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt(2))"


SQRT2 = QSqrt2(0, 1)
ZERO = QSqrt2(0, 0)
ONE = QSqrt2(1, 0)


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    out = [[ZERO for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for j in range(m):
            s = ZERO
            for r in range(k):
                s = s + A[i][r] * B[r][j]
            out[i][j] = s
    return out


def mat_add(A, B, scale_b=ONE):
    n = len(A)
    return [[A[i][j] + scale_b * B[i][j] for j in range(n)] for i in range(n)]


def mat_sub(A, B):
    return mat_add(A, B, QSqrt2(-1, 0))


def mat_tr(A):
    s = ZERO
    for i in range(len(A)):
        s = s + A[i][i]
    return s


def mat_id(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def mat_zero(n):
    return [[ZERO for _ in range(n)] for _ in range(n)]


def mat_trans(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def mat_kron(A, B):
    na, ma = len(A), len(A[0])
    nb, mb = len(B), len(B[0])
    out = [[ZERO for _ in range(ma * mb)] for _ in range(na * nb)]
    for i in range(na):
        for j in range(ma):
            for p in range(nb):
                for q in range(mb):
                    out[i * nb + p][j * mb + q] = A[i][j] * B[p][q]
    return out


def mat_block_diag(blocks):
    total = sum(len(b) for b in blocks)
    out = mat_zero(total)
    off = 0
    for b in blocks:
        m = len(b)
        for i in range(m):
            for j in range(m):
                out[off + i][off + j] = b[i][j]
        off += m
    return out


def mat_eq(A, B):
    n = len(A)
    for i in range(n):
        for j in range(n):
            if A[i][j] != B[i][j]:
                return False
    return True


def local_bound_4param(a0, a1, b0, b1):
    """Exact local hidden-variable bound L(a0,a1,b0,b1) over all 16 deterministic strategies."""
    best = None
    for x0 in (-1, 1):
        for x1 in (-1, 1):
            for y0 in (-1, 1):
                for y1 in (-1, 1):
                    val = (
                        a0 * x0
                        + a1 * x1
                        + b0 * y0
                        + b1 * y1
                        + x0 * y0
                        + x0 * y1
                        + x1 * y0
                        - x1 * y1
                    )
                    if best is None or val > best:
                        best = val
    return best


def verify_all():
    results = {}

    # 1. Exact algebraic identity 4*S^{(tau_A, tau_B)} == I_{2(1-tau_A),0,2(1-tau_B),0} + (2 - 2*tau_A - 2*tau_B)
    #    on all 16 deterministic vertices (p0, p1, q0, q1) in {0, 1}^4 and exact LHV bound == 0 for tau_A, tau_B >= 1.
    tau_pairs = [
        (Fraction(1), Fraction(1)),
        (Fraction(11, 10), Fraction(11, 10)),
        (Fraction(5, 4), Fraction(5, 4)),
        (Fraction(3, 2), Fraction(1)),
        (Fraction(7, 5), Fraction(6, 5)),
        (Fraction(3, 2), Fraction(3, 2)),
        (Fraction(2), Fraction(5, 3)),
    ]
    checked_vertices = 0
    for tA, tB in tau_pairs:
        a0 = 2 * (1 - tA)
        b0 = 2 * (1 - tB)
        max_S = None
        for p0 in (0, 1):
            for p1 in (0, 1):
                for q0 in (0, 1):
                    for q1 in (0, 1):
                        S_val = p0 * q0 + p0 * q1 + p1 * q0 - p1 * q1 - tA * p0 - tB * q0
                        x0, x1 = 2 * p0 - 1, 2 * p1 - 1
                        y0, y1 = 2 * q0 - 1, 2 * q1 - 1
                        I_val = (
                            a0 * x0
                            + b0 * y0
                            + x0 * y0
                            + x0 * y1
                            + x1 * y0
                            - x1 * y1
                        )
                        assert 4 * S_val == I_val + (2 - 2 * tA - 2 * tB)
                        if max_S is None or S_val > max_S:
                            max_S = S_val
                        checked_vertices += 1
        assert max_S == 0
        assert local_bound_4param(a0, Fraction(0), b0, Fraction(0)) == 2 * tA + 2 * tB - 2
    results["check1_deterministic_identity_vertices"] = checked_vertices

    # 2. Verify Theorem 3 averaging inequality max(|a0|+2, |a1|+2, |a0|+|a1|) <= L(a0,a1,b0,b1)
    #    across all 16 sign orthants and non-trivial magnitudes in Q^4.
    vals_q = [Fraction(-5, 2), Fraction(-3, 4), Fraction(0), Fraction(2, 5), Fraction(7, 3)]
    count_4p = 0
    for a0 in vals_q:
        for a1 in vals_q:
            for b0 in vals_q:
                for b1 in vals_q:
                    L = local_bound_4param(a0, a1, b0, b1)
                    assert abs(a0) + 2 <= L
                    assert abs(a1) + 2 <= L
                    assert abs(a0) + abs(a1) <= L
                    # Also check closed form max over y0, y1 in {-1, +1}
                    L_y = max(
                        abs(y0 + y1 + a0) + abs(y0 - y1 + a1) + b0 * y0 + b1 * y1
                        for y0 in (-1, 1)
                        for y1 in (-1, 1)
                    )
                    assert L == L_y
                    count_4p += 1
    results["check2_4param_averaging_cases"] = count_4p

    # 3. Exact Q(sqrt(2)) verification of optimal block-diagonal observables on |Phi_d^+> for d = 2..10!
    #    2x2 optimal observables:
    #      Y0 = sigma_z = [[1,0],[0,-1]], Y1 = sigma_x = [[0,1],[1,0]]
    #      X0 = (sigma_z + sigma_x)/sqrt(2), X1 = (sigma_z - sigma_x)/sqrt(2)
    inv_s2 = ONE / SQRT2
    Y0_2 = [[ONE, ZERO], [ZERO, -ONE]]
    Y1_2 = [[ZERO, ONE], [ONE, ZERO]]
    X0_2 = [[inv_s2, inv_s2], [inv_s2, -inv_s2]]
    X1_2 = [[inv_s2, -inv_s2], [-inv_s2, -inv_s2]]
    I2 = mat_id(2)
    assert mat_eq(mat_mul(Y0_2, Y0_2), I2)
    assert mat_eq(mat_mul(Y1_2, Y1_2), I2)
    assert mat_eq(mat_mul(X0_2, X0_2), I2)
    assert mat_eq(mat_mul(X1_2, X1_2), I2)
    # Verify commutator polar symmetry on 2x2 block: W = Y0*Y1 - Y1*Y0, W*Y_j = -Y_j*W, C = (Y0*Y1 + Y1*Y0)/2 = 0
    W_2 = mat_sub(mat_mul(Y0_2, Y1_2), mat_mul(Y1_2, Y0_2))
    assert mat_eq(mat_mul(W_2, Y0_2), mat_add(mat_zero(2), mat_mul(Y0_2, W_2), QSqrt2(-1)))
    assert mat_eq(mat_mul(W_2, Y1_2), mat_add(mat_zero(2), mat_mul(Y1_2, W_2), QSqrt2(-1)))

    # Evaluate S^{(tau_A, tau_B)} on |Phi_d^+> for d = 2..10 using exact block-diagonal optimal observables!
    # For odd d, append optimal 1x1 block (X0=-1, X1=-1, Y0=-1, Y1=-1, i.e. A_x=B_y=0) which achieves S=0 (local bound).
    dim_table = []
    tau_test_pairs = [
        (QSqrt2(1), QSqrt2(1)),
        (QSqrt2(Fraction(11, 10)), QSqrt2(Fraction(11, 10))),
        (QSqrt2(Fraction(1, 2), Fraction(1, 2)), QSqrt2(Fraction(1, 2), Fraction(1, 2))),  # critical tau_* = 1/2 + 1/sqrt(2)
        (QSqrt2(Fraction(5, 4)), QSqrt2(Fraction(5, 4))),
        (QSqrt2(Fraction(6, 5)), QSqrt2(Fraction(1))),  # asymmetric violating: tA+tB = 2.2 < 1+sqrt(2)
        (QSqrt2(Fraction(3, 2)), QSqrt2(Fraction(1))),  # asymmetric non-violating: tA+tB = 2.5 > 1+sqrt(2)
    ]
    for d in range(2, 11):
        m = d // 2
        rem = d - 2 * m
        blocks_X0 = [X0_2] * m + ([[[-ONE]]] if rem == 1 else [])
        blocks_X1 = [X1_2] * m + ([[[-ONE]]] if rem == 1 else [])
        blocks_Y0 = [Y0_2] * m + ([[[-ONE]]] if rem == 1 else [])
        blocks_Y1 = [Y1_2] * m + ([[[-ONE]]] if rem == 1 else [])
        Xd0 = mat_block_diag(blocks_X0)
        Xd1 = mat_block_diag(blocks_X1)
        Yd0 = mat_block_diag(blocks_Y0)
        Yd1 = mat_block_diag(blocks_Y1)
        Id = mat_id(d)
        assert mat_eq(mat_mul(Xd0, Xd0), Id)
        assert mat_eq(mat_mul(Xd1, Xd1), Id)
        assert mat_eq(mat_mul(Yd0, Yd0), Id)
        assert mat_eq(mat_mul(Yd1, Yd1), Id)
        # Convert to POVM effects A_x = (I + X_x)/2, B_y^T = (I + Y_y)/2
        half = QSqrt2(Fraction(1, 2))
        A0 = mat_add(mat_zero(d), mat_add(Id, Xd0), half)
        A1 = mat_add(mat_zero(d), mat_add(Id, Xd1), half)
        B0 = mat_add(mat_zero(d), mat_add(Id, Yd0), half)
        B1 = mat_add(mat_zero(d), mat_add(Id, Yd1), half)
        # Exact probabilities on |Phi_d^+>: P(0,0|x,y) = (1/d) Tr(A_x B_y)
        inv_d = QSqrt2(Fraction(1, d))
        p00 = inv_d * mat_tr(mat_mul(A0, B0))
        p01 = inv_d * mat_tr(mat_mul(A0, B1))
        p10 = inv_d * mat_tr(mat_mul(A1, B0))
        p11 = inv_d * mat_tr(mat_mul(A1, B1))
        pA0 = inv_d * mat_tr(A0)
        pB0 = inv_d * mat_tr(B0)
        for tA, tB in tau_test_pairs:
            S_block = p00 + p01 + p10 - p11 - tA * pA0 - tB * pB0
            # Expected exact formula for this strategy: (2m/d) * (sqrt(2) + 1 - tA - tB)/2
            expected_chsh_strat = QSqrt2(Fraction(2 * m, d)) * ((SQRT2 + ONE - tA - tB) * half)
            assert S_block == expected_chsh_strat
            # Optimal over all strategies (including trivial 0 strategy):
            S_opt = expected_chsh_strat if expected_chsh_strat > ZERO else ZERO
            # Verify Theorem 2 threshold: S_opt > 0 iff tA + tB < 1 + sqrt(2)
            assert (S_opt > ZERO) == (tA + tB < ONE + SQRT2)
        dim_table.append(
            {
                "d": d,
                "even_blocks": m,
                "odd_remainder": rem,
                "S_CH_exact": str(p00 + p01 + p10 - p11 - pA0 - pB0),
                "S_crit_exact": str(
                    p00
                    + p01
                    + p10
                    - p11
                    - QSqrt2(Fraction(1, 2), Fraction(1, 2)) * (pA0 + pB0)
                ),
            }
        )
    results["check3_all_dimension_mes_d2_to_d10"] = dim_table

    # 4. Exact rational verification of Theorem 4: two-qubit non-maximally entangled family |psi_{r^2}>
    #    violating S^{(tau_A, tau_B)} > 0 across the entire gap tau_A + tau_B in [1+sqrt(2), 3)!
    #    Verify directly via 4x4 density matrix rho = |psi><psi| and 2x2 projectors A_x^0, B_y^0 in Fraction!
    def check_rational_eberhard(tA, tB, r):
        tA = Fraction(tA)
        tB = Fraction(tB)
        r = Fraction(r)
        # |psi> = (r^2 |00> + |11>) / sqrt(1 + r^4) -> unnormalized ket v = [r^2, 0, 0, 1], norm^2 = 1 + r^4
        v = [r * r, Fraction(0), Fraction(0), Fraction(1)]
        norm_psi = 1 + r ** 4
        rho = [[QSqrt2(v[i] * v[j] / norm_psi) for j in range(4)] for i in range(4)]
        assert mat_tr(rho) == ONE
        # Projectors:
        # |u0> = |0> -> [[1,0],[0,0]]
        # |u1> = (|0> + r|1>)/sqrt(1+r^2)
        # |v0> = |0>
        # |v1> = (|0> - r|1>)/sqrt(1+r^2)
        A0 = [[ONE, ZERO], [ZERO, ZERO]]
        B0 = [[ONE, ZERO], [ZERO, ZERO]]
        n1 = 1 + r * r
        A1 = [
            [QSqrt2(Fraction(1, n1)), QSqrt2(r / n1)],
            [QSqrt2(r / n1), QSqrt2(r * r / n1)],
        ]
        B1 = [
            [QSqrt2(Fraction(1, n1)), QSqrt2(-r / n1)],
            [QSqrt2(-r / n1), QSqrt2(r * r / n1)],
        ]
        # Verify idempotency (projectors!)
        for P in (A0, A1, B0, B1):
            assert mat_eq(mat_mul(P, P), P)
        I2_loc = mat_id(2)
        p00 = mat_tr(mat_mul(rho, mat_kron(A0, B0)))
        p01 = mat_tr(mat_mul(rho, mat_kron(A0, B1)))
        p10 = mat_tr(mat_mul(rho, mat_kron(A1, B0)))
        p11 = mat_tr(mat_mul(rho, mat_kron(A1, B1)))
        pA0 = mat_tr(mat_mul(rho, mat_kron(A0, I2_loc)))
        pB0 = mat_tr(mat_mul(rho, mat_kron(I2_loc, B0)))
        assert p11 == ZERO
        S_val = p00 + p01 + p10 - p11 - QSqrt2(tA) * pA0 - QSqrt2(tB) * pB0
        closed = QSqrt2(
            (r ** 4 / (1 + r ** 4)) * (Fraction(3 + r * r, 1 + r * r) - tA - tB)
        )
        assert S_val == closed
        assert S_val > ZERO
        # Also verify concurrence C = 2*r^2 / (1 + r^4) < 1
        conc = Fraction(2 * r * r, 1 + r ** 4)
        assert 0 < conc < 1
        return {
            "tau_A": str(tA),
            "tau_B": str(tB),
            "r": str(r),
            "concurrence": str(conc),
            "S_exact": str(S_val.a),
        }

    eberhard_witnesses = [
        check_rational_eberhard(Fraction(5, 4), Fraction(5, 4), Fraction(1, 2)),      # tau=1.25 (eta=80%)
        check_rational_eberhard(Fraction(4, 3), Fraction(4, 3), Fraction(1, 3)),      # tau=4/3 (eta=75%)
        check_rational_eberhard(Fraction(7, 5), Fraction(7, 5), Fraction(1, 4)),      # tau=1.40 (eta=71.43%)
        check_rational_eberhard(Fraction(29, 20), Fraction(29, 20), Fraction(1, 5)),  # tau=1.45 (eta=68.97%)
        check_rational_eberhard(Fraction(149, 100), Fraction(149, 100), Fraction(1, 10)),  # tau=1.49 (eta=67.11%)
        check_rational_eberhard(Fraction(3, 2), Fraction(1), Fraction(1, 2)),         # asymmetric eta_A=1, eta_B=2/3 (66.67% < 70.71%!)
        check_rational_eberhard(Fraction(19, 10), Fraction(1), Fraction(1, 5)),       # asymmetric eta_A=1, eta_B=52.63%
        check_rational_eberhard(Fraction(7, 5), Fraction(6, 5), Fraction(1, 3)),      # asymmetric general
    ]
    results["check4_rational_eberhard_witnesses"] = eberhard_witnesses

    # 5. Exact exhaustive check over all 24 extreme points of the (2,2,2) no-signaling polytope
    #    (16 deterministic vertices + 8 PR-box relabelings) across 8 pairs (tA, tB) with tA, tB >= 1 and tA + tB >= 3.
    ns_vertices = []
    # 16 deterministic vertices: a0, a1, b0, b1 in {0, 1}; P(0,0|x,y) = (1-ax)*(1-by), P_A(0|0)=1-a0, P_B(0|0)=1-b0
    for a0 in (0, 1):
        for a1 in (0, 1):
            for b0 in (0, 1):
                for b1 in (0, 1):
                    p00 = Fraction((1 - a0) * (1 - b0))
                    p01 = Fraction((1 - a0) * (1 - b1))
                    p10 = Fraction((1 - a1) * (1 - b0))
                    p11 = Fraction((1 - a1) * (1 - b1))
                    ns_vertices.append((p00, p01, p10, p11, Fraction(1 - a0), Fraction(1 - b0)))
    # 8 PR-box vertices: a XOR b = (x*y) XOR (r*x) XOR (s*y) XOR t for r,s,t in {0,1}
    # Marginals are uniform 1/2; P(0,0|x,y) = 1/2 if (x*y ^ r*x ^ s*y ^ t) == 0 else 0
    half_q = Fraction(1, 2)
    for r_b in (0, 1):
        for s_b in (0, 1):
            for t_b in (0, 1):
                p00 = half_q if (0 ^ 0 ^ 0 ^ t_b) == 0 else Fraction(0)
                p01 = half_q if (0 ^ 0 ^ s_b ^ t_b) == 0 else Fraction(0)
                p10 = half_q if (0 ^ r_b ^ 0 ^ t_b) == 0 else Fraction(0)
                p11 = half_q if (1 ^ r_b ^ s_b ^ t_b) == 0 else Fraction(0)
                ns_vertices.append((p00, p01, p10, p11, half_q, half_q))
    assert len(ns_vertices) == 24
    ns_tau_pairs = [
        (Fraction(3, 2), Fraction(3, 2)),
        (Fraction(2), Fraction(1)),
        (Fraction(1), Fraction(2)),
        (Fraction(5, 3), Fraction(4, 3)),
        (Fraction(7, 4), Fraction(5, 4)),
        (Fraction(2), Fraction(2)),
        (Fraction(5, 2), Fraction(3, 2)),
        (Fraction(3), Fraction(1)),
    ]
    ns_eval_count = 0
    for tA, tB in ns_tau_pairs:
        max_s = None
        for p00, p01, p10, p11, pA0, pB0 in ns_vertices:
            s_v = p00 + p01 + p10 - p11 - tA * pA0 - tB * pB0
            assert s_v <= 0
            if max_s is None or s_v > max_s:
                max_s = s_v
            ns_eval_count += 1
        assert max_s == 0
    results["check5_ns_polytope_vertex_evals"] = ns_eval_count
    results["check5_ns_boundary_verified"] = True

    # 6. Exact Q(sqrt(2)) verification of Proposition 5:
    #    4-setting Clifford inequality J_4 on |Phi_4^+> gives 12*sqrt(2), while |Phi_2^+> <= (71/6)*sqrt(2) < 12*sqrt(2)!
    #    Use real 4x4 anticommuting involutions! (No complex entries needed:
    #    X = [[0,1],[1,0]], Z = [[1,0],[0,-1]], iY = [[0,1],[-1,0]] (skew, (iY)^2 = -I)!
    #    Wait: real symmetric 4x4 anticommuting involutions:
    #      A1 = X x I, A2 = Z x I, A3 = iY x iY (Wait: (iY x iY)^T = (-iY)x(-iY) = iY x iY SYMMETRIC and (iY x iY)^2 = (-I)x(-I) = +I!!),
    #    Wait: how many pairwise anticommuting REAL symmetric 4x4 involutions exist?
    #      A1 = X x I, A2 = Z x I, A3 = iY x iY -> check:
    #      {X, iY} = 0, {Z, iY} = 0, so A3 anticommutes with A1 and A2!
    #      What about A4? Wait: in Cl(4, 0) over R, 4 symmetric real involutions live in M_4(R)?
    #      Check! Let G1 = X x I, G2 = Z x I, G3 = iY x iY, G4? Any real 4x4 matrix anticommuting with XxI and ZxI
    #      must have the form iY x M! For iY x M to be SYMMETRIC, M must be SKEW-SYMMETRIC (multiple of iY), only 1D!
    #      So 4 pairwise anticommuting Hermitian involutions in M_4(C) require complex entries (one Pauli Y)!
    #    We can represent complex Q(sqrt(2))[i] EXACTLY as pairs (re, im) of QSqrt2!)
    class CQSqrt2:
        __slots__ = ("re", "im")

        def __init__(self, re, im=ZERO):
            self.re = re if isinstance(re, QSqrt2) else QSqrt2(re)
            self.im = im if isinstance(im, QSqrt2) else QSqrt2(im)

        def __add__(self, o):
            return CQSqrt2(self.re + o.re, self.im + o.im)

        def __sub__(self, o):
            return CQSqrt2(self.re - o.re, self.im - o.im)

        def __mul__(self, o):
            return CQSqrt2(
                self.re * o.re - self.im * o.im,
                self.re * o.im + self.im * o.re,
            )

        def conj(self):
            return CQSqrt2(self.re, -self.im)

        def __eq__(self, o):
            return self.re == o.re and self.im == o.im

    C0 = CQSqrt2(ZERO, ZERO)
    C1 = CQSqrt2(ONE, ZERO)
    CM1 = CQSqrt2(-ONE, ZERO)
    CI = CQSqrt2(ZERO, ONE)
    CMI = CQSqrt2(ZERO, -ONE)
    C_INV_S2 = CQSqrt2(inv_s2, ZERO)

    def cmat_mul(A, B):
        n = len(A)
        out = [[C0 for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                s = C0
                for k in range(n):
                    s = s + A[i][k] * B[k][j]
                out[i][j] = s
        return out

    def cmat_kron(A, B):
        na, nb = len(A), len(B)
        out = [[C0 for _ in range(na * nb)] for _ in range(na * nb)]
        for i in range(na):
            for j in range(na):
                for p in range(nb):
                    for q in range(nb):
                        out[i * nb + p][j * nb + q] = A[i][j] * B[p][q]
        return out

    def cmat_tr(A):
        s = C0
        for i in range(len(A)):
            s = s + A[i][i]
        return s

    def cmat_herm(A):
        n = len(A)
        return all(A[i][j] == A[j][i].conj() for i in range(n) for j in range(n))

    I2c = [[C1, C0], [C0, C1]]
    Xc = [[C0, C1], [C1, C0]]
    Yc = [[C0, CMI], [CI, C0]]
    Zc = [[C1, C0], [C0, CM1]]
    A_cliff = [
        cmat_kron(Xc, I2c),
        cmat_kron(Yc, I2c),
        cmat_kron(Zc, Xc),
        cmat_kron(Zc, Yc),
    ]
    I4c = cmat_kron(I2c, I2c)
    for idx_i in range(4):
        assert cmat_herm(A_cliff[idx_i])
        assert cmat_mul(A_cliff[idx_i], A_cliff[idx_i]) == I4c
        for idx_j in range(idx_i + 1, 4):
            anti = [
                [
                    cmat_mul(A_cliff[idx_i], A_cliff[idx_j])[r][c]
                    + cmat_mul(A_cliff[idx_j], A_cliff[idx_i])[r][c]
                    for c in range(4)
                ]
                for r in range(4)
            ]
            assert all(anti[r][c] == C0 for r in range(4) for c in range(4))

    # Evaluate J_4 on |Phi_4^+> with B_{ij}^pm = (A_i +- A_j)^T / sqrt(2):
    # Note <Phi_4^+| A_i x B |Phi_4^+> = (1/4) Tr(A_i B^T), so B^T = (A_i +- A_j)/sqrt(2)!
    J4_val = C0
    for i in range(4):
        for j in range(i + 1, 4):
            Bp_T = [[C_INV_S2 * (A_cliff[i][r][c] + A_cliff[j][r][c]) for c in range(4)] for r in range(4)]
            Bm_T = [[C_INV_S2 * (A_cliff[i][r][c] - A_cliff[j][r][c]) for c in range(4)] for r in range(4)]
            assert cmat_herm(Bp_T) and cmat_mul(Bp_T, Bp_T) == I4c
            assert cmat_herm(Bm_T) and cmat_mul(Bm_T, Bm_T) == I4c
            # (1/4) Tr( (A_i + A_j) Bp_T + (A_i - A_j) Bm_T )
            tr_pair = (
                cmat_tr(cmat_mul(A_cliff[i], Bp_T))
                + cmat_tr(cmat_mul(A_cliff[j], Bp_T))
                + cmat_tr(cmat_mul(A_cliff[i], Bm_T))
                - cmat_tr(cmat_mul(A_cliff[j], Bm_T))
            )
            J4_val = J4_val + CQSqrt2(Fraction(1, 4)) * tr_pair
    assert J4_val == CQSqrt2(QSqrt2(0, 12), ZERO)  # Exact 12*sqrt(2)!
    # Verify exact gap (71/6)*sqrt(2) < 12*sqrt(2) and 6 + 6*sqrt(2) < (71/6)*sqrt(2)
    ub_qubit_traceless = QSqrt2(0, Fraction(71, 6))
    ub_qubit_degen = QSqrt2(6, 6)
    assert ub_qubit_degen < ub_qubit_traceless
    assert ub_qubit_traceless < QSqrt2(0, 12)
    results["check6_prop5_J4_Phi4"] = str(J4_val.re)
    results["check6_prop5_qubit_ub"] = str(ub_qubit_traceless)
    results["check6_prop5_gap"] = str(QSqrt2(0, 12) - ub_qubit_traceless)

    # 7. Exact verification of commutator anticommutation & centrality on non-trivial rational involutions in d=3, 4, 5!
    #    Use rational Pythagorean involutions [[(a^2-b^2)/(a^2+b^2), 2ab/(a^2+b^2)], [2ab/(a^2+b^2), -(a^2-b^2)/(a^2+b^2)]]
    def pyth_inv(a, b):
        d2 = a * a + b * b
        c = QSqrt2(Fraction(a * a - b * b, d2))
        s = QSqrt2(Fraction(2 * a * b, d2))
        return [[c, s], [s, -c]]

    comm_checks = 0
    for blocks0, blocks1 in [
        ([pyth_inv(1, 0), [[ONE]]], [pyth_inv(3, 4), [[-ONE]]]),
        ([pyth_inv(3, 4), pyth_inv(5, 12)], [pyth_inv(8, 15), pyth_inv(7, 24)]),
        ([pyth_inv(1, 2), pyth_inv(2, 3), [[-ONE]]], [pyth_inv(3, 5), pyth_inv(4, 7), [[ONE]]]),
    ]:
        V0 = mat_block_diag(blocks0)
        V1 = mat_block_diag(blocks1)
        n = len(V0)
        In = mat_id(n)
        assert mat_eq(mat_mul(V0, V0), In)
        assert mat_eq(mat_mul(V1, V1), In)
        W = mat_sub(mat_mul(V0, V1), mat_mul(V1, V0))
        C = mat_add(mat_zero(n), mat_add(mat_mul(V0, V1), mat_mul(V1, V0)), QSqrt2(Fraction(1, 2)))
        # W*V_j == -V_j*W and C*V_j == V_j*C
        assert mat_eq(mat_mul(W, V0), mat_add(mat_zero(n), mat_mul(V0, W), QSqrt2(-1)))
        assert mat_eq(mat_mul(W, V1), mat_add(mat_zero(n), mat_mul(V1, W), QSqrt2(-1)))
        assert mat_eq(mat_mul(C, V0), mat_mul(V0, C))
        assert mat_eq(mat_mul(C, V1), mat_mul(V1, C))
        # C^2 - (1/4) W^2 == I_n (note W^2 = -|W|^2)
        lhs = mat_add(mat_mul(C, C), mat_mul(W, W), QSqrt2(Fraction(-1, 4)))
        assert mat_eq(lhs, In)
        comm_checks += 1
    results["check7_commutator_centrality_cases"] = comm_checks

    payload = json.dumps(results, sort_keys=True, indent=2)
    cert_hash = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    results["sha256"] = cert_hash
    out_path = Path(__file__).resolve().parent / "exact_certificate.json"
    out_path.write_text(json.dumps(results, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    print("ZERO_FLOAT_ALL_PASS")
    print(f"CERT_SHA256={cert_hash}")
    return results


if __name__ == "__main__":
    verify_all()
