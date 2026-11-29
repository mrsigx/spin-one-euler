#!/usr/bin/env python3
"""
verify_o1_suite7_v3.py — Ancillary deterministic exact-rational verification
suite for "A pure C^1 Liouville theorem for stationary self-similar 3D Euler
profiles in the regime a > b > 0".

Uses Python standard library and exact fractions.Fraction arithmetic only.
Refuses optimized execution (-O / -OO) with exit code 2.
Scope qualification: Certifies algebraic identities, scaling exponents, matrix
identities, and explicit fixtures only; does NOT certify analytic limit-set,
null-basin, or global PDE existence/nonexistence proofs.
"""

from __future__ import annotations

import json
import os
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

if not __debug__:
    sys.stderr.write("REFUSED: verify_o1_suite7_v3.py must not run with -O or -OO.\n")
    sys.exit(2)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


Vec3 = Tuple[Fraction, Fraction, Fraction]
Mat3 = Tuple[Vec3, Vec3, Vec3]


def F(num: int, den: int = 1) -> Fraction:
    return Fraction(num, den)


def v_add(u: Vec3, v: Vec3) -> Vec3:
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2])


def v_sub(u: Vec3, v: Vec3) -> Vec3:
    return (u[0] - v[0], u[1] - v[1], u[2] - v[2])


def v_scale(c: Fraction, u: Vec3) -> Vec3:
    return (c * u[0], c * u[1], c * u[2])


def v_dot(u: Vec3, v: Vec3) -> Fraction:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def v_cross(u: Vec3, v: Vec3) -> Vec3:
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def m_vec(M: Mat3, v: Vec3) -> Vec3:
    return (v_dot(M[0], v), v_dot(M[1], v), v_dot(M[2], v))


def m_T(M: Mat3) -> Mat3:
    return (
        (M[0][0], M[1][0], M[2][0]),
        (M[0][1], M[1][1], M[2][1]),
        (M[0][2], M[1][2], M[2][2]),
    )


def m_mul(A: Mat3, B: Mat3) -> Mat3:
    BT = m_T(B)
    return tuple(
        tuple(v_dot(A[i], BT[j]) for j in range(3))  # type: ignore[misc]
        for i in range(3)
    )  # type: ignore[return-value]


def m_add(A: Mat3, B: Mat3) -> Mat3:
    return tuple(
        tuple(A[i][j] + B[i][j] for j in range(3))  # type: ignore[misc]
        for i in range(3)
    )  # type: ignore[return-value]


def m_scale(c: Fraction, A: Mat3) -> Mat3:
    return tuple(
        tuple(c * A[i][j] for j in range(3))  # type: ignore[misc]
        for i in range(3)
    )  # type: ignore[return-value]


def m_trace(A: Mat3) -> Fraction:
    return A[0][0] + A[1][1] + A[2][2]


def m_det(A: Mat3) -> Fraction:
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )


def m_cof(A: Mat3) -> Mat3:
    rows: List[Vec3] = []
    for i in range(3):
        row: List[Fraction] = []
        r_idx = [r for r in range(3) if r != i]
        for j in range(3):
            c_idx = [c for c in range(3) if c != j]
            minor = (
                A[r_idx[0]][c_idx[0]] * A[r_idx[1]][c_idx[1]]
                - A[r_idx[0]][c_idx[1]] * A[r_idx[1]][c_idx[0]]
            )
            sign = F(1) if (i + j) % 2 == 0 else F(-1)
            row.append(sign * minor)
        rows.append((row[0], row[1], row[2]))
    return (rows[0], rows[1], rows[2])


def curl_from_jac(J: Mat3) -> Vec3:
    return (J[2][1] - J[1][2], J[0][2] - J[2][0], J[1][0] - J[0][1])


Poly3 = Dict[Tuple[int, int, int], Fraction]


def p_clean(p: Poly3) -> Poly3:
    return {k: v for k, v in p.items() if v != 0}


def p_add(a: Poly3, b: Poly3) -> Poly3:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, F(0)) + v
    return p_clean(out)


def p_sub(a: Poly3, b: Poly3) -> Poly3:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, F(0)) - v
    return p_clean(out)


def p_scale(c: Fraction, a: Poly3) -> Poly3:
    if c == 0:
        return {}
    return {k: c * v for k, v in a.items()}


def p_mul(a: Poly3, b: Poly3) -> Poly3:
    out: Poly3 = {}
    for (i1, j1, k1), v1 in a.items():
        for (i2, j2, k2), v2 in b.items():
            key = (i1 + i2, j1 + j2, k1 + k2)
            out[key] = out.get(key, F(0)) + v1 * v2
    return p_clean(out)


def p_pow(a: Poly3, n: int) -> Poly3:
    out: Poly3 = {(0, 0, 0): F(1)}
    for _ in range(n):
        out = p_mul(out, a)
    return out


def p_diff(a: Poly3, axis: int) -> Poly3:
    out: Poly3 = {}
    for (i, j, k), v in a.items():
        exps = [i, j, k]
        e = exps[axis]
        if e > 0:
            exps[axis] = e - 1
            key = (exps[0], exps[1], exps[2])
            out[key] = out.get(key, F(0)) + v * e
    return p_clean(out)


def p_integrate_box(
    a: Poly3,
    bx: Tuple[Fraction, Fraction],
    by: Tuple[Fraction, Fraction],
    bz: Tuple[Fraction, Fraction],
) -> Fraction:
    s = F(0)
    for (i, j, k), v in a.items():
        ix = (bx[1] ** (i + 1) - bx[0] ** (i + 1)) / (i + 1)
        iy = (by[1] ** (j + 1) - by[0] ** (j + 1)) / (j + 1)
        iz = (bz[1] ** (k + 1) - bz[0] ** (k + 1)) / (k + 1)
        s += v * ix * iy * iz
    return s


# ---------------------------------------------------------------------------
# Check 7.1: Drift head, Weber rates across a > b > 0, and negative controls
# ---------------------------------------------------------------------------
def check_7_1_drift_head_and_general_ab() -> dict:
    ab_cases = [
        (F(5, 9), F(4, 9)),
        (F(3, 5), F(2, 5)),
        (F(7, 10), F(3, 10)),
        (F(2, 1), F(1, 1)),
    ]
    state = 20261126

    def next_q() -> Fraction:
        nonlocal state
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        num = (state % 19) - 9
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        den = (state % 5) + 1
        return F(num, den)

    case_summaries = []
    for a, b in ab_cases:
        d = a - b
        m = 3 * b
        k = m + d
        require(b > 0 and d > 0 and k - m == d, "Parameter condition a > b > 0 failed")
        h_pos, h_neg, H_mis = 0, 0, 0
        for _ in range(50):
            x = (next_q(), next_q(), next_q())
            V = (next_q(), next_q(), next_q())
            d00, d01, d02 = next_q(), next_q(), next_q()
            d10, d11, d12 = next_q(), next_q(), next_q()
            d20, d21 = next_q(), next_q()
            d22 = -(d00 + d11)
            DV: Mat3 = ((d00, d01, d02), (d10, d11, d12), (d20, d21, d22))
            B = v_add(v_scale(b, x), V)
            bI: Mat3 = ((b, F(0), F(0)), (F(0), b, F(0)), (F(0), F(0), b))
            DB = m_add(bI, DV)
            Omega = curl_from_jac(DV)

            grad_P = v_sub(v_scale(-a, V), m_vec(DV, B))
            grad_pi = v_sub(grad_P, v_scale(a * b, x))
            grad_h_def = v_add(m_vec(m_T(DB), B), grad_pi)
            grad_h_id = v_sub(v_cross(B, Omega), v_scale(d, B))
            require(grad_h_def == grad_h_id, "grad h identity failed")
            require(v_dot(B, grad_h_def) == -d * v_dot(B, B), "B.grad h identity failed")

            grad_H = v_add(m_vec(m_T(DV), V), grad_P)
            B_dot_grad_H = v_dot(B, grad_H)
            require(
                B_dot_grad_H == -a * v_dot(V, V) + b * v_dot(x, grad_P),
                "B.grad H identity failed",
            )
            if B_dot_grad_H > 0:
                h_pos += 1
            elif B_dot_grad_H < 0:
                h_neg += 1
            if grad_H != v_sub(v_cross(V, Omega), v_scale(d, V)):
                H_mis += 1
        require(h_pos > 0 and h_neg > 0 and H_mis > 0, "Negative control H failed")
        case_summaries.append({
            "a": str(a), "b": str(b), "d": str(d), "m": str(m), "k": str(k),
            "jets": 50, "H_pos": h_pos, "H_neg": h_neg,
        })

    # Elgindi exponent regime: u ~ (-t)^{gamma} V(x/(-t)^{1+gamma}) => a = -gamma < 0, b = 1+gamma > 1
    elg_gamma = F(1, 10)
    elg_a, elg_b = -elg_gamma, 1 + elg_gamma
    require(elg_a < 0 and elg_b > 1 and (elg_a - elg_b) < -1, "Elgindi outside-scope check failed")

    return {
        "pass": True,
        "ab_cases_verified": case_summaries,
        "elgindi_regime_outside_scope": {"a": str(elg_a), "b": str(elg_b), "d": str(elg_a - elg_b)},
    }


# ---------------------------------------------------------------------------
# Check 7.2: Exact line of bad equilibria at (5/9, 4/9) + rank-2 kernel check
# ---------------------------------------------------------------------------
def check_7_2_line_of_equilibria() -> dict:
    a, b, d, m, k = F(5, 9), F(4, 9), F(1, 9), F(4, 3), F(13, 9)
    D0: Mat3 = ((F(0), F(1), F(0)), (F(0), -d, F(0)), (F(0), F(0), k))
    bI: Mat3 = ((b, F(0), F(0)), (F(0), b, F(0)), (F(0), F(0), b))
    H0: Mat3 = m_add(D0, m_scale(F(-1), bI))
    require(m_trace(H0) == 0 and m_trace(D0) == m and m_det(D0) == 0, "Trace/det failed")

    # Rank-2 algebraic proof that ker(D0) == span(e1): det(D0)=0, cofactor nonzero, D0 e1 = 0
    cofD0 = m_cof(D0)
    require(any(c != 0 for row in cofD0 for c in row), "rank(D0) < 2")
    require(m_vec(D0, (F(1), F(0), F(0))) == (F(0), F(0), F(0)), "e1 not in ker(D0)")

    M_press = m_add(H0, m_mul(H0, H0))
    require(M_press == m_T(M_press), "H0 + H0^2 not symmetric")
    expected_diag = (F(-20, 81), F(-20, 81), F(2, 1))
    for i in range(3):
        for j in range(3):
            require(
                M_press[i][j] == (expected_diag[i] if i == j else F(0)),
                "H0 + H0^2 unexpected entry",
            )

    pts = [(F(1), F(2), F(3)), (F(-5, 3), F(7, 2), F(-11, 5)), (F(4), F(0), F(0))]
    for x in pts:
        V = m_vec(H0, x)
        B = v_add(v_scale(b, x), V)
        require(B == m_vec(D0, x), "B != D0 x")
        grad_P = v_scale(F(-1), m_vec(M_press, x))
        res = v_add(v_add(v_scale(a, V), m_vec(H0, B)), grad_P)
        require(res == (F(0), F(0), F(0)), "Momentum residual nonzero")

    Omega = curl_from_jac(H0)
    require(Omega == (F(0), F(0), F(-1)), "Omega != -e3")
    require(m_vec(D0, Omega) == v_scale(k, Omega), "D0 Omega != k Omega")

    S0 = m_scale(F(1, 2), m_add(D0, m_T(D0)))
    omega_S0_omega = v_dot(Omega, m_vec(S0, Omega))
    require(omega_S0_omega == k * v_dot(Omega, Omega) and omega_S0_omega > m * v_dot(Omega, Omega), "Badness check failed")

    neg_D0 = m_scale(F(-1), D0)
    require(neg_D0[1][1] == d and neg_D0[2][2] == -k, "Backward rates mismatch")

    # Constant sublinear passing control: unique good equilibrium x* = -c/b
    c = (F(3, 5), F(-7, 4), F(2, 3))
    x_star = v_scale(F(-1) / b, c)
    require(v_add(v_scale(b, x_star), c) == (F(0), F(0), F(0)), "Constant control eq failed")

    return {
        "pass": True,
        "H0_plus_H0sq_symmetric": True,
        "H0_plus_H0sq_diag": [str(v) for v in expected_diag],
        "momentum_residual_zero_pts": len(pts),
        "ker_D0_equals_span_e1_proved": True,
        "D0_eigenvalues": [str(D0[0][0]), str(D0[1][1]), str(D0[2][2])],
        "Omega": [str(v) for v in Omega],
        "omega_S0_omega_gt_m": str(omega_S0_omega),
        "backward_x2_rate": str(neg_D0[1][1]),
        "constant_sublinear_control_pass": True,
    }


# ---------------------------------------------------------------------------
# Check 7.2b: Proposition 9 polynomial equalities for ALL (a, b) via 3x3 grid
# ---------------------------------------------------------------------------
def check_7_2b_prop9_general_ab() -> dict:
    # Every matrix/quadratic/cofactor entry below has degree <= 2 in each of a and b;
    # exact agreement on a 3x3 grid certifies all polynomial EQUALITIES for all (a, b).
    # Domain positivity (k = a+2b > 0, k - 3b = a - b > 0) follows separately from a > b > 0.
    I3: Mat3 = ((F(1), F(0), F(0)), (F(0), F(1), F(0)), (F(0), F(0), F(1)))
    E = [(F(1), F(0), F(0)), (F(0), F(1), F(0)), (F(0), F(0), F(1))]
    n = 0
    for a in (F(4), F(5), F(13, 2)):
        for b in (F(1), F(2), F(3)):
            d, k = a - b, a + 2 * b
            D0: Mat3 = ((F(0), F(1), F(0)), (F(0), -d, F(0)), (F(0), F(0), k))
            H0 = m_add(D0, m_scale(-b, I3))
            require(m_trace(H0) == 0, "tr H0 != 0")
            M = m_add(m_mul(H0, H0), m_scale(a + b, H0))
            require(
                M == ((-a * b, F(0), F(0)), (F(0), -a * b, F(0)), (F(0), F(0), 2 * (a + b) ** 2)),
                "H0^2 + (a+b)H0 != diag(-ab, -ab, 2(a+b)^2)",
            )
            require(m_add(m_mul(H0, H0), H0) != M, "Negative control a+b -> 1 not caught")
            for x in E:
                V, B = m_vec(H0, x), m_vec(D0, x)
                require(v_add(v_scale(b, x), V) == B, "B != D0 x")
                require(
                    v_sub(v_add(v_scale(a, V), m_vec(H0, B)), m_vec(M, x)) == (F(0), F(0), F(0)),
                    "Momentum residual != 0",
                )
            Q = m_add(
                m_add(m_scale(F(1, 2), m_mul(m_T(D0), D0)), m_scale(F(-1, 2), M)),
                m_scale(-a * b / 2, I3),
            )
            require(
                Q == ((F(0), F(0), F(0)), (F(0), (1 + d * d) / 2, F(0)), (F(0), F(0), -d * k / 2)),
                "h != ((1+d^2)x2^2 - dk x3^2)/2",
            )
            Om = curl_from_jac(H0)
            require(Om == (F(0), F(0), F(-1)) and m_vec(D0, Om) == v_scale(k, Om), "Omega/eigenvalue identity failed")
            # Polynomial rank-2 witness: det(D0)=0, D0 e1=0, and cofactor(D0)_{1,0} == -k = -(a+2b)
            # (equivalently rows {0,2}, cols {1,2} minor equals +k); k>0 and k-3b=a-b>0 hold on a>b>0.
            cofD0 = m_cof(D0)
            require(m_det(D0) == 0 and m_vec(D0, E[0]) == (F(0), F(0), F(0)), "det/ker identity failed")
            require(cofD0[1][0] == -k and (k - 3 * b) == (a - b), "Polynomial cofactor/gap witness failed")
            n += 1
    return {
        "pass": True,
        "grid_points": n,
        "certifies_polynomial_identities_all_ab": True,
        "rank2_cofactor_witness": "cof(D0)[1][0] == -(a+2b)",
    }


# ---------------------------------------------------------------------------
# Check 7.3: Rank-2 transverse quadratic h & Lemma 6 cofactor/cross identity
# ---------------------------------------------------------------------------
def check_7_3_rank2_and_cofactor() -> dict:
    a, b, d, k = F(5, 9), F(4, 9), F(1, 9), F(13, 9)
    D0: Mat3 = ((F(0), F(1), F(0)), (F(0), -d, F(0)), (F(0), F(0), k))
    bI: Mat3 = ((b, F(0), F(0)), (F(0), b, F(0)), (F(0), F(0), b))
    H0 = m_add(D0, m_scale(F(-1), bI))
    M_press = m_add(H0, m_mul(H0, H0))

    X = [{(1, 0, 0): F(1)}, {(0, 1, 0): F(1)}, {(0, 0, 1): F(1)}]
    B_poly = [
        p_add(p_add(p_scale(D0[i][0], X[0]), p_scale(D0[i][1], X[1])), p_scale(D0[i][2], X[2]))
        for i in range(3)
    ]
    half_B2: Poly3 = {}
    for Bi in B_poly:
        half_B2 = p_add(half_B2, p_scale(F(1, 2), p_mul(Bi, Bi)))
    P_poly: Poly3 = {}
    for i in range(3):
        for j in range(3):
            if M_press[i][j] != 0:
                P_poly = p_add(P_poly, p_scale(F(-1, 2) * M_press[i][j], p_mul(X[i], X[j])))
    ab_half_r2: Poly3 = {}
    for Xi in X:
        ab_half_r2 = p_add(ab_half_r2, p_scale(a * b * F(1, 2), p_mul(Xi, Xi)))
    h_poly = p_sub(p_add(half_B2, P_poly), ab_half_r2)

    for (i, j, kk), coeff in h_poly.items():
        require(i == 0 and j + kk == 2, f"Unexpected h_poly term {(i, j, kk)}: {coeff}")

    rhs_poly = [
        p_sub(p_scale(F(-1), B_poly[1]), p_scale(d, B_poly[0])),
        p_sub(B_poly[0], p_scale(d, B_poly[1])),
        p_scale(-d, B_poly[2]),
    ]
    for axis in range(3):
        require(p_diff(h_poly, axis) == rhs_poly[axis], f"Poly grad h mismatch axis {axis}")

    state = 77712345

    def next_int() -> int:
        nonlocal state
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        return (state % 11) - 5

    checked_mats = 0
    det_ne_1_count = 0
    neg_det_caught = 0
    alpha = F(7, 13)
    Omega0 = (F(2), F(-3), F(5))
    n = (F(1), F(4), F(-2))
    eu, ev = (F(1), F(2), F(-1)), (F(3), F(-1), F(2))
    require(v_dot(Omega0, n) != 0, "Omega0.n unexpectedly 0")

    while checked_mats < 50:
        D: Mat3 = (
            (F(next_int()), F(next_int()), F(next_int())),
            (F(next_int()), F(next_int()), F(next_int())),
            (F(next_int()), F(next_int()), F(next_int())),
        )
        detD = m_det(D)
        if detD == 0 or D == m_T(D):
            continue
        cofD = m_cof(D)
        prod = m_mul(m_T(D), cofD)
        detI: Mat3 = ((detD, F(0), F(0)), (F(0), detD, F(0)), (F(0), F(0), detD))
        require(prod == detI, "D^T cof(D) != (det D) I")

        # Direct Lemma 6 area-vector identity: (D e_u) x (D e_v) == cof(D) (e_u x e_v)
        require(
            v_cross(m_vec(D, eu), m_vec(D, ev)) == m_vec(cofD, v_cross(eu, ev)),
            "(D e_u) x (D e_v) != cof(D)(e_u x e_v)",
        )

        Omega1 = v_scale(alpha / detD, m_vec(D, Omega0))
        lhs = v_dot(Omega1, m_vec(cofD, n))
        rhs = alpha * v_dot(Omega0, n)
        require(lhs == rhs, "Shrinking-disk Cauchy flux identity failed")

        if detD != 1:
            det_ne_1_count += 1
            Omega1_bad = v_scale(alpha, m_vec(D, Omega0))
            if v_dot(Omega1_bad, m_vec(cofD, n)) != rhs:
                neg_det_caught += 1
        checked_mats += 1

    require(det_ne_1_count > 0 and neg_det_caught == det_ne_1_count, "det!=1 catch rate < 100%")

    return {
        "pass": True,
        "h_poly_terms": {f"x1^{i}*x2^{j}*x3^{kk}": str(v) for (i, j, kk), v in sorted(h_poly.items())},
        "cofactor_matrices_checked": checked_mats,
        "cross_product_cofactor_verified": checked_mats,
        "det_ne_1_count": det_ne_1_count,
        "negative_control_omit_det_caught": neg_det_caught,
    }


# ---------------------------------------------------------------------------
# Check 7.4: Similarity Morrey weight (used in Proposition 12(2))
# ---------------------------------------------------------------------------
def check_7_4_similarity_morrey_weight() -> dict:
    a, b = F(5, 9), F(4, 9)
    s_exp = 3 * b - 2 * (a + b)
    int_exp = s_exp + 1
    int_factor = F(1) / int_exp
    require(s_exp == F(-2, 3) and int_exp == F(1, 3) and int_factor == 3, "Tonelli factor mismatch")
    require(F(-3, 4) + F(9, 4) * int_exp == 0, "R^{3/4} did not cancel")
    tail_radial_exp = F(-3, 4) + 2 * F(-9, 4) + 2
    require(tail_radial_exp == F(-13, 4) and tail_radial_exp < -1, "Tail radial exp wrong")
    return {
        "pass": True,
        "s_exponent": str(s_exp),
        "tonelli_factor": str(int_factor),
        "net_R_exponent": "0",
        "tail_radial_exponent": str(tail_radial_exp),
    }


# ---------------------------------------------------------------------------
# Check 7.5: Proposition 10 parabolic-window exponents, ramp w, and pulse
# ---------------------------------------------------------------------------
def check_7_5_parent_window() -> dict:
    dur_exp = F(8, 9) * F(9, 4)
    diss_exp = F(8, 9) * F(3, 4)
    require(dur_exp == 2 and diss_exp == F(2, 3), "Euler cylinder exponent wrong")

    early_exp = F(-7, 4) + F(3, 2) + F(1) + F(-1) + F(1, 2) * diss_exp
    visc_exp = F(-7, 4) + (F(-1) + F(3, 2) + F(1)) + F(1, 2) * diss_exp
    require(early_exp == F(1, 12) and visc_exp == F(1, 12), "1/12 exponent wrong")

    def w_from_indicator(tau: Fraction) -> Fraction:
        hi = min(F(-1, 2), max(F(-1), tau))
        return 2 * (hi - F(-1))

    w_samples = {}
    for tau in [F(-1), F(-7, 8), F(-3, 4), F(-1, 2), F(-1, 4), F(0)]:
        val = w_from_indicator(tau)
        exp_val = 2 * (tau + 1) if tau <= F(-1, 2) else F(1)
        require(val == exp_val, f"w({tau}) mismatch")
        w_samples[str(tau)] = str(val)

    # Pulse support (-2 r^{9/4}, -r^{9/4}) lies inside [-r^2/2, 0] iff 2 r^{1/4} <= 1/2 iff r <= 4^{-4} = 1/256
    r_crit = F(1, 4 ** 4)
    require(w_from_indicator(-2 * F(1, 4)) == F(1), "Pulse support left endpoint not in w=1 plateau at r=1/256")
    require(w_from_indicator(-2 * F(1, 3)) < F(1), "Larger r should fail w=1 plateau")

    pulse_exp = F(-7, 4) + F(-1) + F(-5, 2) + F(3) + F(9, 4)
    pulse_exp_bad = F(-7, 4) + F(-5, 2) + F(3) + F(9, 4)
    require(pulse_exp == 0 and pulse_exp_bad == 1, "Pulse exponent check failed")

    return {
        "pass": True,
        "euler_duration_exp": str(dur_exp),
        "euler_dissipation_exp": str(diss_exp),
        "early_error_exp": str(early_exp),
        "viscous_error_exp": str(visc_exp),
        "ramp_w_indicator_samples": w_samples,
        "w_eq_1_threshold_r": str(r_crit),
        "pulse_exp": str(pulse_exp),
        "negative_control_omit_grad_exp": str(pulse_exp_bad),
    }


# ---------------------------------------------------------------------------
# Check 7.6: Signed solenoidal packet fixture and exact compact integration
# ---------------------------------------------------------------------------
def check_7_6_signed_packet() -> dict:
    x1: Poly3 = {(1, 0, 0): F(1)}
    x2: Poly3 = {(0, 1, 0): F(1)}
    x3: Poly3 = {(0, 0, 1): F(1)}
    one: Poly3 = {(0, 0, 0): F(1)}

    phi = p_mul(p_mul(x1, x1), x2)
    U = [p_diff(phi, 1), p_scale(F(-1), p_diff(phi, 0)), {}]
    div_U = p_add(p_add(p_diff(U[0], 0), p_diff(U[1], 1)), p_diff(U[2], 2))
    require(div_U == {}, "div U != 0")

    conv = []
    for i in range(3):
        term: Poly3 = {}
        for j in range(3):
            term = p_add(term, p_mul(U[j], p_diff(U[i], j)))
        conv.append(term)
    curl_conv = [
        p_sub(p_diff(conv[2], 1), p_diff(conv[1], 2)),
        p_sub(p_diff(conv[0], 2), p_diff(conv[2], 0)),
        p_sub(p_diff(conv[1], 0), p_diff(conv[0], 1)),
    ]
    require(curl_conv[0] == {} and curl_conv[1] == {} and curl_conv[2] == {(1, 1, 0): F(4)}, "curl_conv wrong")

    bx, by, bz = (F(1), F(2)), (F(1), F(2)), (F(0), F(1))
    f1 = p_mul(p_pow(p_sub(x1, one), 4), p_pow(p_sub(p_scale(F(2), one), x1), 4))
    f2 = p_mul(p_pow(p_sub(x2, one), 4), p_pow(p_sub(p_scale(F(2), one), x2), 4))
    f3 = p_mul(p_pow(x3, 4), p_pow(p_sub(one, x3), 4))
    zeta = p_mul(p_mul(f1, f2), f3)

    psi = [p_diff(zeta, 1), p_scale(F(-1), p_diff(zeta, 0)), {}]
    require(p_add(p_diff(psi[0], 0), p_diff(psi[1], 1)) == {}, "div psi != 0")

    Spsi = [
        [p_scale(F(1, 2), p_add(p_diff(psi[i], j), p_diff(psi[j], i))) for j in range(3)]
        for i in range(3)
    ]
    require(p_add(p_add(Spsi[0][0], Spsi[1][1]), Spsi[2][2]) == {}, "tr(Spsi) != 0")

    T_full = [[p_mul(U[i], U[j]) for j in range(3)] for i in range(3)]
    tr_T = p_add(p_add(T_full[0][0], T_full[1][1]), T_full[2][2])
    T_dev = [
        [p_sub(T_full[i][j], p_scale(F(1, 3), tr_T)) if i == j else T_full[i][j] for j in range(3)]
        for i in range(3)
    ]

    contr_full: Poly3 = {}
    contr_dev: Poly3 = {}
    for i in range(3):
        for j in range(3):
            contr_full = p_add(contr_full, p_mul(T_full[i][j], Spsi[i][j]))
            contr_dev = p_add(contr_dev, p_mul(T_dev[i][j], Spsi[i][j]))
    require(contr_full == contr_dev, "Full != deviatoric contraction")

    I_full = p_integrate_box(contr_full, bx, by, bz)
    I_ibp = p_integrate_box(p_scale(F(-1), p_mul(curl_conv[2], zeta)), bx, by, bz)
    require(I_full == I_ibp and I_full < 0, "Packet integral check failed")

    return {
        "pass": True,
        "box": ["[1,2]", "[1,2]", "[0,1]"],
        "curl_conv_3": "4*x1*x2",
        "full_equals_deviatoric_pointwise": True,
        "integral_full_exact": str(I_full),
        "integral_ibp_exact": str(I_ibp),
    }


# ---------------------------------------------------------------------------
# Check 7.7: Proposition 12 zoom scaling, S=T^{1/6} exponents, swirl orthogonality
# ---------------------------------------------------------------------------
def check_7_7_prop12_exponents_and_swirl() -> dict:
    nu, T = F(1, 4), F(-1, 4)  # r-exponents of nu and T
    require(nu + T == 0, "nu*T != 1")
    require(
        F(5, 4) + F(9, 4) == F(7, 2) == 2 * F(5, 4) + 1 == F(5, 2) + 1 == nu + F(5, 4) + 2,
        "NS zoom scaling mismatch",
    )
    require(1 + F(4, 9) * T == F(8, 9) and F(9, 4) + T == 2, "Zoom window != Q_eu(r^{8/9})")
    diss = F(9, 2) - 3 - F(9, 4) + F(8, 9) * F(3, 4)
    require(diss == F(-1, 12) == F(1, 3) * T, "Dissipation != M T^{1/3}")
    s = F(1, 6)
    require(2 * s - 1 + F(1, 3) == F(-1, 3) and F(-5, 2) * s == F(-5, 12) and s < F(4, 9), "S=T^{1/6} exponents failed")
    require(3 / F(12, 5) == F(5, 4) and F(-5, 9) + F(4, 9) * F(5, 4) == 0, "Weak-L^q mean/time exponent failed")
    # Negative control: S = T^{1/3} fails to decay (2*(1/3) - 2/3 == 0)
    require(2 * F(1, 3) - F(2, 3) == 0, "Negative control S=T^{1/3} failed")

    # Pure-swirl orthogonality: radial f = 1 + |x|^2 => ((v.grad)v) . Jx == 0; non-radial f = 1 + x1 fails
    x1: Poly3 = {(1, 0, 0): F(1)}
    x2: Poly3 = {(0, 1, 0): F(1)}
    x3: Poly3 = {(0, 0, 1): F(1)}
    one: Poly3 = {(0, 0, 0): F(1)}
    rho2 = p_add(p_add(p_mul(x1, x1), p_mul(x2, x2)), p_mul(x3, x3))

    def swirl_dot(f: Poly3) -> Poly3:
        v = [p_scale(F(-1), p_mul(x2, f)), p_mul(x1, f), {}]
        conv = [
            p_add(
                p_add(p_mul(v[0], p_diff(v[i], 0)), p_mul(v[1], p_diff(v[i], 1))),
                p_mul(v[2], p_diff(v[i], 2)),
            )
            for i in range(3)
        ]
        Jx = [p_scale(F(-1), x2), x1, {}]
        return p_add(p_mul(conv[0], Jx[0]), p_mul(conv[1], Jx[1]))

    require(swirl_dot(p_add(one, rho2)) == {}, "(v.grad)v not orthogonal to Jx for radial f")
    require(swirl_dot(p_add(one, x1)) != {}, "Negative control: non-radial f not caught")

    return {
        "pass": True,
        "zoom_dissipation_exp": str(diss),
        "S_exp": str(s),
        "early_time_T_exps": ["-1/3", "-5/12"],
        "swirl_orthogonal": True,
        "non_radial_control_caught": True,
    }


def main() -> int:
    results = {
        "schema": "O1-SUITE7-VERIFICATION-V3",
        "scope_qualification": "Exact rational checks of algebraic identities, scaling exponents, matrix identities, and explicit fixtures only; does not certify analytic limit-set, null-basin, or global PDE existence/nonexistence proofs.",
        "determinism_note": "Written as canonical LF-delimited UTF-8 bytes; python_version records the interpreter used and is excluded from cross-interpreter byte-determinism claims.",
        "python_version": sys.version.split()[0],
        "checks": {
            "7.1_drift_head_and_general_ab": check_7_1_drift_head_and_general_ab(),
            "7.2_line_of_equilibria": check_7_2_line_of_equilibria(),
            "7.2b_prop9_general_ab": check_7_2b_prop9_general_ab(),
            "7.3_rank2_and_cofactor": check_7_3_rank2_and_cofactor(),
            "7.4_similarity_morrey_weight": check_7_4_similarity_morrey_weight(),
            "7.5_parent_window": check_7_5_parent_window(),
            "7.6_signed_packet": check_7_6_signed_packet(),
            "7.7_prop12_exponents_and_swirl": check_7_7_prop12_exponents_and_swirl(),
        },
        "verdict": "SUITE_7_V3_PASS",
    }

    out_path = os.environ.get("SUITE7_OUT_JSON")
    payload = json.dumps(results, indent=2, sort_keys=True) + "\n"
    if out_path:
        Path(out_path).write_bytes(payload.encode("utf-8"))
    sys.stdout.write(payload)
    return 0


if __name__ == "__main__":
    sys.exit(main())
