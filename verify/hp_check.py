#!/usr/bin/env python3
"""
Layer 2: 50-digit (and 120-digit for instanton asymptotics) mpmath verification
of all constants, matrix extremizers, tight-frame realizations, asymptotics,
and phase-transition splittings. Prints HP_ALL_PASS on success.
"""

import mpmath as mp


def solve_x_tz(p: mp.mpf, d: int) -> mp.mpf:
    # Unique root > 1 of x^p - 2*x - (d - 1) = 0
    f = lambda x: x**p - 2 * x - (d - 1)
    lo = mp.mpf("1.0")
    hi = mp.power(2 * d + 4, 1 / (p - 1)) + mp.mpf("2.0")
    while f(hi) <= 0:
        hi *= 2
    for _ in range(80):
        mid = (lo + hi) / 2
        if f(mid) <= 0:
            lo = mid
        else:
            hi = mid
    return mp.findroot(f, (lo + hi) / 2)


def C_tz(p: mp.mpf, d: int) -> tuple[mp.mpf, mp.mpf]:
    x = solve_x_tz(p, d)
    val = mp.sqrt(x * (x + d - 1)) / mp.power(x**p + d - 1, 1 / p)
    return val, x


def solve_x_star(p: mp.mpf, d: int) -> mp.mpf:
    # Unique root > (d-1)^(1/p) of x/(x+d-1) + x^q/(x^q+d-1) - 2*x^p/(x^p+d-1) = 0
    q = p / (2 - p)
    f = lambda u: (
        1 / (1 + (d - 1) * mp.exp(-u))
        + 1 / (1 + (d - 1) * mp.exp(-q * u))
        - 2 / (1 + (d - 1) * mp.exp(-p * u))
    )
    a = mp.log(d - 1)
    u_lo = max(mp.mpf("1e-6"), a / p + mp.mpf("1e-6"))
    u_hi = u_lo + mp.mpf("1.0")
    while f(u_hi) > 0:
        u_hi *= 2
    # Bisection followed by secant/Newton polish
    for _ in range(80):
        mid = (u_lo + u_hi) / 2
        if f(mid) > 0:
            u_lo = mid
        else:
            u_hi = mid
    u_root = mp.findroot(f, (u_lo + u_hi) / 2)
    return mp.exp(u_root)


def C_star(p: mp.mpf, d: int) -> tuple[mp.mpf, mp.mpf]:
    q = p / (2 - p)
    x = solve_x_star(p, d)
    val = mp.sqrt(x + d - 1) * mp.power(x**q + d - 1, 1 / (2 * q)) / mp.power(x**p + d - 1, 1 / p)
    return val, x


def main() -> None:
    mp.mp.dps = 60
    checks = 0

    # 1. Benchmark (d=2, p=3/2) exact quadratic-surd identity
    p32 = mp.mpf(3) / 2
    c_st, x_st = C_star(p32, 2)
    c_tz_val, x_tz_val = C_tz(p32, 2)
    c_closed = mp.power((107 + 51 * mp.sqrt(17)) / 256, mp.mpf(1) / 6)
    s_closed = (1 + mp.sqrt(17)) / 2
    t_closed = (s_closed + mp.sqrt(s_closed**2 - 4)) / 2
    x_closed = t_closed**2
    assert abs(c_st - c_closed) < mp.mpf("1e-50"), f"C* mismatch: {abs(c_st - c_closed)}"
    assert abs(x_st - x_closed) < mp.mpf("1e-50"), f"x* mismatch: {abs(x_st - x_closed)}"
    assert c_tz_val < mp.mpf(207) / 200 < c_st
    print(f"BENCHMARK d=2 p=3/2: C_TZ={mp.nstr(c_tz_val, 18)} < 1.035 < C*={mp.nstr(c_st, 18)}")
    checks += 3

    # 2. Exact cubic all-dimensional constant c_3(2) = 2^(-1/3) * phi^(5/6)
    phi = (1 + mp.sqrt(5)) / 2
    c3_closed = mp.power(2, -mp.mpf(1) / 3) * mp.power(phi, mp.mpf(5) / 6)
    c3_tz, x3_tz = C_tz(mp.mpf(3), 2)
    assert abs(x3_tz - phi) < mp.mpf("1e-50")
    assert abs(c3_tz - c3_closed) < mp.mpf("1e-50")
    print(f"CUBIC d=2 p=3: c_3(2)={mp.nstr(c3_closed, 18)}, phi={mp.nstr(phi, 18)}")
    checks += 2

    # 3. Separation grid: C_TZ < C* < d^(1/2 - 1/(2p)) for 1 < p < 2, and C_TZ < d^(1/2 - 1/(2p)) for p >= 2
    for d in [2, 3, 4, 5, 10]:
        for p_num, p_den in [(5, 4), (3, 2), (7, 4), (19, 10)]:
            p = mp.mpf(p_num) / p_den
            cs, xs = C_star(p, d)
            ct, xt = C_tz(p, d)
            zh = mp.power(d, mp.mpf(1) / 2 - 1 / (2 * p))
            assert ct < cs < zh, f"Separation failed at d={d}, p={p}"
            assert xs > mp.power(d - 1, 1 / p)
            checks += 2
        for p_num, p_den in [(2, 1), (5, 2), (3, 1), (4, 1), (6, 1)]:
            p = mp.mpf(p_num) / p_den
            ct, xt = C_tz(p, d)
            zh = mp.power(d, mp.mpf(1) / 2 - 1 / (2 * p))
            assert ct < zh, f"Upper separation failed at d={d}, p={p}"
            checks += 1

    # 4. Direct 50-digit matrix verification of non-equiangular m=3, n=2 isotropic-cone tight frame!
    # Weights r = (2/5, 3/10, 3/10) * (x* + 1), phases theta = (0, +arccos(-2/3), -arccos(-2/3))
    # M = diag(x*, 1), gamma = (x*^3 + 1)/(x* + 1), c = 1/gamma
    r_base = [mp.mpf(2) / 5, mp.mpf(3) / 10, mp.mpf(3) / 10]
    cos_t = [mp.mpf(1), mp.mpf(-2) / 3, mp.mpf(-2) / 3]
    sin_t = [mp.mpf(0), mp.sqrt(5) / 3, -mp.sqrt(5) / 3]
    a1 = mp.sqrt(x_st / (x_st + 1))
    a2 = mp.sqrt(1 / (x_st + 1))
    gamma = (x_st**3 + 1) / (x_st + 1)
    c_scale = 1 / gamma
    # Build S = sum A_k and M_mat = sum |A_k| as 2x2 complex matrices (actually real if using complex phases? Here real/complex!)
    S_mat = mp.matrix(2, 2)
    M_mat = mp.matrix(2, 2)
    for k in range(3):
        rk = r_base[k] * (x_st + 1)
        vk = mp.matrix([[a1], [a2 * (cos_t[k] + mp.j * sin_t[k])]])
        # u_k = sqrt(c) * M^{(q-1)/2} v_k = sqrt(c) * diag(x*, 1) v_k  (since (q-1)/2 = (3-1)/2 = 1!)
        uk = mp.sqrt(c_scale) * mp.matrix([[x_st * vk[0]], [vk[1]]])
        # Verify unit norms
        assert abs(mp.re((vk.transpose_conj() * vk)[0]) - 1) < mp.mpf("1e-50")
        assert abs(mp.re((uk.transpose_conj() * uk)[0]) - 1) < mp.mpf("1e-50")
        S_mat += rk * (uk * vk.transpose_conj())
        M_mat += rk * (vk * vk.transpose_conj())
    # Verify M_mat == diag(x*, 1) and S_mat == sqrt(c) * diag(x*^2, 1)
    assert abs(M_mat[0, 0] - x_st) < mp.mpf("1e-50")
    assert abs(M_mat[1, 1] - 1) < mp.mpf("1e-50")
    assert abs(M_mat[0, 1]) < mp.mpf("1e-50")
    assert abs(S_mat[0, 0] - mp.sqrt(c_scale) * x_st**2) < mp.mpf("1e-50")
    assert abs(S_mat[1, 1] - mp.sqrt(c_scale)) < mp.mpf("1e-50")
    assert abs(S_mat[0, 1]) < mp.mpf("1e-50")
    # Compute exact Schatten 3/2 ratio
    num_s = mp.power(abs(S_mat[0, 0]) ** p32 + abs(S_mat[1, 1]) ** p32, 1 / p32)
    den_m = mp.power(abs(M_mat[0, 0]) ** p32 + abs(M_mat[1, 1]) ** p32, 1 / p32)
    assert abs(num_s / den_m - c_closed) < mp.mpf("1e-50")
    print(f"TIGHT_FRAME m=3 n=2 p=3/2: |ratio - C*| = {mp.nstr(abs(num_s/den_m - c_closed), 6)}")
    checks += 13

    # 5. Universal large-d limit: C_{p, d} / d^(1/2 - 1/(2p)) -> 2^(-1/p)
    for p_str in ["1.25", "1.5", "1.75", "2.0", "3.0", "4.0"]:
        p = mp.mpf(p_str)
        target = mp.power(2, -1 / p)
        d_big = 10**8
        if p < 2:
            val, _ = C_star(p, d_big)
        else:
            val, _ = C_tz(p, d_big)
        ratio = val / mp.power(d_big, mp.mpf(1) / 2 - 1 / (2 * p))
        err = abs(ratio - target)
        assert err < mp.mpf("1e-2"), f"Large-d mismatch at p={p}: {ratio} vs {target}"
        checks += 1

    # 6. Instanton splitting at p -> 2- checked at 140 digits!
    mp.mp.dps = 140
    for d in [2, 3, 4]:
        x2 = 1 + mp.sqrt(d)
        c2 = mp.sqrt((1 + mp.sqrt(d)) / 2)
        prev_err = mp.mpf("1.0")
        for eps_str in ["0.1", "0.05", "0.02", "0.01"]:
            eps = mp.mpf(eps_str)
            p = 2 - eps
            q = p / (2 - p)
            cs, _ = C_star(p, d)
            ct, xt = C_tz(p, d)
            diff = cs - ct
            assert diff > 0
            # Exact leading formula using x_tz:
            pred_xt = ct * (d - 1) / (2 * q) * mp.power(xt, -q)
            rel_xt = abs(diff / pred_xt - 1)
            assert rel_xt < mp.mpf("1e-3"), f"Instanton xt mismatch d={d} eps={eps}: {rel_xt}"
            # Explicit asymptotic formula using x_2 = 1 + sqrt(d):
            pred_x2 = c2 * (d - 1) * (2 - p) / (2 * p) * mp.power(x2, -q - 1 - 1 / mp.sqrt(d))
            rel_x2 = abs(diff / pred_x2 - 1)
            assert rel_x2 < prev_err, f"Instanton x2 not converging d={d} eps={eps}: {rel_x2} >= {prev_err}"
            prev_err = rel_x2
            checks += 2
        print(f"INSTANTON d={d} eps=0.01: rel_err(x_2 formula)={mp.nstr(prev_err, 6)}")

    # 7. Commuting 3x3 diagonal barrier for p > 4 (all the way down to p = 4.01!)
    mp.mp.dps = 60
    for p_str, r_str in [("4.01", "1e-10"), ("4.1", "0.05"), ("4.5", "0.25"), ("5.0", "0.5"), ("6.0", "0.5"), ("8.0", "0.5")]:
        p = mp.mpf(p_str)
        r = mp.mpf(r_str)
        lhs = (2 + (2 * r) ** p) / (1 + r**p)
        D = (r**2) / mp.power(1 + r**p, 2 / p)
        rhs = (1 + D) ** p + (1 - D) ** p
        assert lhs < rhs, f"Barrier failed at p={p_str}, r={r_str}"
        checks += 1

    print(f"HP_TOTAL_CHECKS={checks}")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
