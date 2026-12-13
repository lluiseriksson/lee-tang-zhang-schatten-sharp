#!/usr/bin/env python3
"""
Layer 3: Independent pytest -W error verification suite with randomized
complex arbitrary-rank tests, tight-frame realizations, and adversarial
negative controls.
"""

import ast
import os
import tempfile
from pathlib import Path

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import mpmath as mp
import numpy as np
import pytest

from verify_zero_float import audit_ast


def sp_norm(M: np.ndarray, p: float) -> float:
    s = np.linalg.svd(M, compute_uv=False)
    return float(np.sum(s**p) ** (1.0 / p))


def mat_abs(A: np.ndarray) -> np.ndarray:
    _U, s, Vt = np.linalg.svd(A, full_matrices=False)
    return (Vt.conj().T * s) @ Vt


def C_tz_float(p: float, d: int) -> tuple[float, float]:
    mp.mp.dps = 30
    pm = mp.mpf(str(p))
    f = lambda t: t**pm - 2 * t - (d - 1)
    lo = mp.mpf("1.0")
    hi = mp.power(2 * d + 4, 1 / (pm - 1)) + mp.mpf("2.0")
    while f(hi) <= 0:
        hi *= 2
    for _ in range(60):
        mid = (lo + hi) / 2
        if f(mid) <= 0:
            lo = mid
        else:
            hi = mid
    x = mp.findroot(f, (lo + hi) / 2)
    val = mp.sqrt(x * (x + d - 1)) / mp.power(x**pm + d - 1, 1 / pm)
    return float(val), float(x)


def C_star_float(p: float, d: int) -> tuple[float, float]:
    mp.mp.dps = 30
    pm = mp.mpf(str(p))
    q = pm / (2 - pm)
    f = lambda u: (
        1 / (1 + (d - 1) * mp.exp(-u))
        + 1 / (1 + (d - 1) * mp.exp(-q * u))
        - 2 / (1 + (d - 1) * mp.exp(-pm * u))
    )
    u_lo = max(mp.mpf("1e-5"), mp.log(d - 1) / pm + mp.mpf("1e-5"))
    u_hi = u_lo + mp.mpf("1.0")
    while f(u_hi) > 0:
        u_hi *= 2
    for _ in range(60):
        mid = (u_lo + u_hi) / 2
        if f(mid) > 0:
            u_lo = mid
        else:
            u_hi = mid
    u = mp.findroot(f, (u_lo + u_hi) / 2)
    x = mp.exp(u)
    val = mp.sqrt(x + d - 1) * mp.power(x**q + d - 1, 1 / (2 * q)) / mp.power(x**pm + d - 1, 1 / pm)
    return float(val), float(x)


def build_biequiangular(d: int, p: float) -> list[np.ndarray]:
    """Construct the exact bi-equiangular rank-1 extremizer in M_d(R) for 1 < p < 2."""
    _, x = C_star_float(p, d)
    q = p / (2.0 - p)
    y = x**q
    ones = np.ones((d, 1))
    I = np.eye(d)
    J = ones @ ones.T
    # v_k columns of V, u_k columns of U with Gram matrices V^T V = G, U^T U = L
    # v_k = sqrt(1/(x+d-1)) * (sqrt(d)*e_k + (sqrt(x)-1)/sqrt(d) * 1)
    # normalized so ||v_k|| = 1:
    c_v = np.sqrt(d / (x + d - 1.0))
    V = c_v * (I + ((np.sqrt(x) - 1.0) / d) * J)
    c_u = np.sqrt(d / (y + d - 1.0))
    U = c_u * (I + ((np.sqrt(y) - 1.0) / d) * J)
    return [np.outer(U[:, k], V[:, k]) for k in range(d)]


@pytest.mark.parametrize("p", [1.25, 1.5, 1.75])
@pytest.mark.parametrize("n", [2, 3, 4])
def test_theorem1_subhilbertian_arbitrary_rank_complex(p: float, n: int) -> None:
    """Theorem 1 (1 < p < 2): random arbitrary-rank complex matrices obey c_p^{abs}(m,n) <= C*_{p,n}."""
    rng = np.random.default_rng(100 * n + int(round(100 * p)))
    c_bound, _ = C_star_float(p, n)
    for m in [2, n, n + 2]:
        for _ in range(30):
            As = [rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)) for _ in range(m)]
            ratio = sp_norm(sum(As), p) / sp_norm(sum(mat_abs(A) for A in As), p)
            assert ratio <= c_bound + 1e-11


@pytest.mark.parametrize("p", [2.0, 2.5, 3.0, 4.0, 6.0])
@pytest.mark.parametrize("n", [2, 3, 4])
def test_theorem1_superhilbertian_arbitrary_rank_complex(p: float, n: int) -> None:
    """Theorem 1 (p >= 2): random arbitrary-rank complex matrices obey c_p^{abs}(m,n) <= C^TZ_{p,n}."""
    rng = np.random.default_rng(200 * n + int(round(100 * p)))
    c_bound, _ = C_tz_float(p, n)
    for m in [2, n, n + 2]:
        for _ in range(30):
            As = [rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)) for _ in range(m)]
            ratio = sp_norm(sum(As), p) / sp_norm(sum(mat_abs(A) for A in As), p)
            assert ratio <= c_bound + 1e-11


@pytest.mark.parametrize("p", [1.25, 1.5, 1.75])
@pytest.mark.parametrize("m,n", [(2, 4), (3, 5), (4, 3), (3, 3)])
def test_theorem2_rank1_sharpness_and_bound(p: float, m: int, n: int) -> None:
    """Theorem 2 (1 < p < 2): rank-1 families obey bound C*_{p, min(m,n)} and attain it."""
    d = min(m, n)
    c_bound, _ = C_star_float(p, d)
    rng = np.random.default_rng(300 * m + 10 * n + int(round(100 * p)))
    for _ in range(40):
        As = []
        for _k in range(m):
            u = rng.normal(size=n) + 1j * rng.normal(size=n)
            v = rng.normal(size=n) + 1j * rng.normal(size=n)
            As.append(np.outer(u, v.conj()))
        ratio = sp_norm(sum(As), p) / sp_norm(sum(mat_abs(A) for A in As), p)
        assert ratio <= c_bound + 1e-11

    # Exact attainment by bi-equiangular rank-1 family embedded in M_n(C)
    base = build_biequiangular(d, p)
    As_opt = []
    for k in range(m):
        M = np.zeros((n, n), dtype=complex)
        if k < d:
            M[:d, :d] = base[k]
        As_opt.append(M)
    ratio_opt = sp_norm(sum(As_opt), p) / sp_norm(sum(mat_abs(A) for A in As_opt), p)
    assert abs(ratio_opt - c_bound) < 1e-12


def test_theorem2_tight_frame_non_equiangular_m_gt_n() -> None:
    """Theorem 2: non-equiangular isotropic-cone tight frames (m > n) attain C*_{3/2, 2}."""
    p = 1.5
    c_star, x_star = C_star_float(p, 2)
    a1 = np.sqrt(x_star / (x_star + 1.0))
    a2 = np.sqrt(1.0 / (x_star + 1.0))
    gamma = (x_star**3 + 1.0) / (x_star + 1.0)
    c_scale = 1.0 / gamma

    # Case 1: m=3, n=2 with unequal weights (2/5, 3/10, 3/10)
    weights = [0.4, 0.3, 0.3]
    phases = [1.0 + 0j, -2.0 / 3.0 + 1j * np.sqrt(5.0) / 3.0, -2.0 / 3.0 - 1j * np.sqrt(5.0) / 3.0]
    As = []
    for w, ph in zip(weights, phases):
        v = np.array([a1, a2 * ph], dtype=complex)
        u = np.sqrt(c_scale) * np.array([x_star * v[0], v[1]], dtype=complex)
        assert abs(np.vdot(v, v) - 1.0) < 1e-12
        assert abs(np.vdot(u, u) - 1.0) < 1e-12
        As.append(w * (x_star + 1.0) * np.outer(u, v.conj()))
    ratio = sp_norm(sum(As), p) / sp_norm(sum(mat_abs(A) for A in As), p)
    assert abs(ratio - c_star) < 1e-12

    # Case 2: m=4, n=2 with unequal weights (1/3, 1/6, 1/3, 1/6) and phases (1, i, -1, -i)
    weights4 = [1.0 / 3.0, 1.0 / 6.0, 1.0 / 3.0, 1.0 / 6.0]
    phases4 = [1.0, 1j, -1.0, -1j]
    As4 = []
    for w, ph in zip(weights4, phases4):
        v = np.array([a1, a2 * ph], dtype=complex)
        u = np.sqrt(c_scale) * np.array([x_star * v[0], v[1]], dtype=complex)
        As4.append(w * (x_star + 1.0) * np.outer(u, v.conj()))
    ratio4 = sp_norm(sum(As4), p) / sp_norm(sum(mat_abs(A) for A in As4), p)
    assert abs(ratio4 - c_star) < 1e-12


@pytest.mark.parametrize("n", [2, 3, 4, 6])
def test_theorem3_cubic_all_dimensions(n: int) -> None:
    """Theorem 3: all-dimensional cubic bound c_3(2) = 2^(-1/3) * phi^(5/6) and denominator lemmas."""
    phi = 0.5 * (1.0 + np.sqrt(5.0))
    c3 = (2.0 ** (-1.0 / 3.0)) * (phi ** (5.0 / 6.0))
    rng = np.random.default_rng(700 + n)
    for _ in range(50):
        A = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        B = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
        H = mat_abs(A)
        K = mat_abs(B)
        # Verify both intermediate Schatten-Holder bounds
        a = sp_norm(H, 3.0)
        b = sp_norm(K, 3.0)
        D = sp_norm(H @ K, 1.5)
        tr_hk2 = float(np.real(np.trace(H @ K @ K)))
        tr_h2k = float(np.real(np.trace(H @ H @ K)))
        assert tr_hk2 + 1e-10 >= (D**2) / a
        assert tr_h2k + 1e-10 >= (D**2) / b
        # Verify final cubic bound
        ratio = sp_norm(A + B, 3.0) / sp_norm(H + K, 3.0)
        assert ratio <= c3 + 1e-11


def test_negative_control_tang_zhang_fails_all_subhilbertian() -> None:
    """Adversarial negative control: C^TZ strictly fails on 1 < p < 2 for all tested (d, p)."""
    for d in [2, 3, 4, 5]:
        for p in [1.25, 1.5, 1.75]:
            c_tz, _ = C_tz_float(p, d)
            As = build_biequiangular(d, p)
            ratio = sp_norm(sum(As), p) / sp_norm(sum(mat_abs(A) for A in As), p)
            assert ratio > c_tz + 1e-6


def test_negative_control_rank_rigidity_and_cone_perturbation() -> None:
    """Adversarial negative control: breaking rank-1 or cone condition strictly drops ratio below C*."""
    p = 1.5
    c_star, x_star = C_star_float(p, 2)
    A1, A2 = build_biequiangular(2, p)
    # Control A: perturb A1 to rank 2
    U, s, Vt = np.linalg.svd(A1)
    A1_rk2 = A1 + 0.05 * np.outer(U[:, 1], Vt[1, :])
    r_rk2 = sp_norm(A1_rk2 + A2, p) / sp_norm(mat_abs(A1_rk2) + mat_abs(A2), p)
    assert r_rk2 < c_star - 1e-5

    # Control B: move vectors off the isotropic cone (perturb x away from x_star)
    x_bad = x_star * 1.15
    q = 3.0
    y_bad = x_bad**q
    ones = np.ones((2, 1))
    I = np.eye(2)
    J = ones @ ones.T
    V = np.sqrt(2.0 / (x_bad + 1.0)) * (I + 0.5 * (np.sqrt(x_bad) - 1.0) * J)
    U = np.sqrt(2.0 / (y_bad + 1.0)) * (I + 0.5 * (np.sqrt(y_bad) - 1.0) * J)
    B1, B2 = np.outer(U[:, 0], V[:, 0]), np.outer(U[:, 1], V[:, 1])
    r_cone = sp_norm(B1 + B2, p) / sp_norm(mat_abs(B1) + mat_abs(B2), p)
    assert r_cone < c_star - 1e-5


def test_negative_control_p4_commuting_barrier() -> None:
    """Adversarial negative control: (a,b,D)-decoupled bound fails for p > 4 on 3x3 diagonal pairs."""
    for p in [4.5, 5.0, 6.0, 8.0]:
        r = 0.25 if p < 5.0 else 0.5
        scale = (1.0 + r**p) ** (-1.0 / p)
        H = scale * np.diag([r, 1.0, 0.0])
        K = scale * np.diag([r, 0.0, 1.0])
        assert abs(sp_norm(H, p) - 1.0) < 1e-12
        assert abs(sp_norm(K, p) - 1.0) < 1e-12
        D = sp_norm(H @ K, p / 2.0)
        lhs = sp_norm(H + K, p) ** p
        rhs = (1.0 + D) ** p + (1.0 - D) ** p
        assert lhs < rhs - 1e-6


def test_negative_control_ast_auditor_catches_violations() -> None:
    """Adversarial negative control: verify_zero_float.audit_ast detects float/math violations."""
    with tempfile.TemporaryDirectory() as td:
        bad1 = Path(td) / "bad1.py"
        bad1.write_text("x = 1.5\n", encoding="utf-8")
        assert audit_ast(bad1) == (0, 1, 0)

        bad2 = Path(td) / "bad2.py"
        bad2.write_text("import math\ny = float(3)\n", encoding="utf-8")
        assert audit_ast(bad2) == (1, 0, 1)

        good = Path(td) / "good.py"
        good.write_text("from fractions import Fraction\nx = Fraction(3, 2)\n", encoding="utf-8")
        assert audit_ast(good) == (0, 0, 0)


class TestCommutingThresholdP2To4:
    """Verify the if-and-only-if commuting decoupled threshold on p in [2, 4]."""

    @pytest.mark.parametrize("p", [2.0, 2.25, 2.5, 3.0, 3.5, 3.9, 4.0])
    def test_pointwise_hyperbolic_superadditivity(self, p):
        """(h + k)^p >= h^p + k^p + (2^p - 2)(hk)^{p/2} for all h, k >= 0 when 2 <= p <= 4."""
        u = np.linspace(0.0, 6.0, 400)
        h = np.exp(u)
        k = np.exp(-u)
        lhs = (h + k) ** p
        rhs = h ** p + k ** p + (2.0 ** p - 2.0) * (h * k) ** (p / 2.0)
        assert np.all(lhs >= rhs - 1e-10 * lhs)

    @pytest.mark.parametrize("p", [2.1, 2.5, 3.0, 3.5, 3.95, 4.0])
    def test_commuting_decoupled_holds_for_p_in_2_4(self, p):
        """||H + K||_p^p >= (1 + ||HK||_{p/2})^p + (1 - ||HK||_{p/2})^p for commuting PSD ||H||_p=||K||_p=1."""
        rng = np.random.default_rng(202604 + int(round(p * 100)))
        for n in [2, 3, 5, 10]:
            for _ in range(80):
                h = rng.exponential(scale=1.0, size=n)
                k = rng.exponential(scale=1.0, size=n)
                # Also stress near-singular and correlated diagonals
                if rng.random() < 0.35:
                    k = h ** rng.uniform(0.2, 3.0)
                h = h / (np.sum(h ** p) ** (1.0 / p))
                k = k / (np.sum(k ** p) ** (1.0 / p))
                lhs = float(np.sum((h + k) ** p))
                D = float(np.sum((h * k) ** (p / 2.0)) ** (2.0 / p))
                D = min(D, 1.0)
                rhs = (1.0 + D) ** p + (1.0 - D) ** p
                assert lhs >= rhs - 1e-11

