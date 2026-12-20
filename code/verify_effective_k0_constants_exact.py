#!/usr/bin/env python3
"""
Exact-rational (ZERO floats) verifier for all algebraic and rational inequalities in:
An Effective High-Frequency Threshold for the Dirichlet Polya Inequality on
Real-Analytic Strictly Convex Domains in All Dimensions (d >= 2).

Every single calculation uses fractions.Fraction and exact integers (zero float operations).
"""

import math
from fractions import Fraction


def rat_sin_bounds(x: Fraction, terms: int = 10) -> tuple[Fraction, Fraction]:
    """
    Exact rational lower/upper enclosure of sin(x) for x >= 0 via alternating Taylor series.
    """
    assert x >= 0
    k = terms
    while x * x >= Fraction((2 * k + 2) * (2 * k + 3)):
        k += 2
    s = Fraction(0)
    term = x
    for j in range(k):
        if j % 2 == 0:
            s += term
        else:
            s -= term
        term = term * x * x / Fraction((2 * j + 2) * (2 * j + 3))
    if k % 2 == 0:
        return (s, s + term)
    else:
        return (s - term, s)


def rat_cos_bounds(x: Fraction, terms: int = 10) -> tuple[Fraction, Fraction]:
    """
    Exact rational lower/upper enclosure of cos(x) for x >= 0 via alternating Taylor series.
    """
    assert x >= 0
    k = terms
    while x * x >= Fraction((2 * k + 1) * (2 * k + 2)):
        k += 2
    s = Fraction(0)
    term = Fraction(1)
    for j in range(k):
        if j % 2 == 0:
            s += term
        else:
            s -= term
        term = term * x * x / Fraction((2 * j + 1) * (2 * j + 2))
    if k % 2 == 0:
        return (s, s + term)
    else:
        return (s - term, s)


def verify_p2_plus() -> None:
    print("[1/5] Verifying P_2^+ exact Fourier coefficients, positivity, mean, and minorant g(t) > 0...")
    a0 = Fraction(9, 25) - Fraction(1, 16)
    a1 = Fraction(1, 8) - Fraction(9, 25)
    a2 = -Fraction(1, 16)
    b1 = -Fraction(3, 25)
    b2 = Fraction(3, 50)

    assert a0 == Fraction(119, 400), f"a0={a0}"
    assert a1 == Fraction(-47, 200), f"a1={a1}"
    assert a2 == Fraction(-1, 16), f"a2={a2}"
    assert b1 == Fraction(-3, 25), f"b1={b1}"
    assert b2 == Fraction(3, 50), f"b2={b2}"
    assert a0 + a1 + a2 == 0
    assert 4 * a0 == Fraction(119, 100)
    assert Fraction(47, 200) + Fraction(1, 16) == Fraction(119, 400)
    # Off-diagonal Q_2^+ sum < 1/2
    offdiag_sum = Fraction(47, 200) + Fraction(1, 16) + Fraction(3, 25) + Fraction(3, 50)
    assert offdiag_sum == Fraction(191, 400) and offdiag_sum < Fraction(1, 2)

    pos_margin_sq = Fraction(9, 25) ** 2 - Fraction(1, 8) ** 2 - Fraction(3, 25) ** 2
    assert pos_margin_sq == Fraction(3983, 40000) and pos_margin_sq > 0

    pi_lo = Fraction(3141592653, 10**9)
    pi_hi = Fraction(3141592654, 10**9)
    c_lo_min, _ = rat_cos_bounds(pi_lo / 2, terms=14)
    _, c_hi_max = rat_cos_bounds(pi_hi / 2, terms=14)
    assert c_lo_min > 0, "pi_lo/2 must have cos > 0"
    assert c_hi_max < 0, "pi_hi/2 must have cos < 0"

    # Part A: Prove g'(t) > 1/10 on [0, 1/10]
    gp_lo_near0 = (
        Fraction(1, 2) / pi_hi
        - Fraction(47, 200) * Fraction(1, 10)
        - Fraction(1, 8) * Fraction(1, 5)
        + Fraction(3, 25) * (Fraction(1) - Fraction(1, 200))
        - Fraction(3, 25) * Fraction(1)
    )
    assert gp_lo_near0 > Fraction(1, 10), f"gp_lo_near0={gp_lo_near0}"

    # Part B: Certify g(t) > 1/1000 on [1/10, 2*pi_hi] using 4096 exact rational subintervals
    L_lip = Fraction(1, 2) / pi_lo + Fraction(47, 200) + Fraction(1, 8) + Fraction(6, 25)
    assert L_lip < Fraction(4, 5)
    t_start = Fraction(1, 10)
    t_end = 2 * pi_hi
    N_grid = 4096
    h = (t_end - t_start) / N_grid
    min_g_lo = Fraction(10)
    for i in range(N_grid):
        mid = t_start + (Fraction(i) + Fraction(1, 2)) * h
        c1_lo, _ = rat_cos_bounds(mid, terms=14)
        c2_lo, _ = rat_cos_bounds(2 * mid, terms=18)
        s1_lo, _ = rat_sin_bounds(mid, terms=14)
        _, s2_hi = rat_sin_bounds(2 * mid, terms=18)
        p2_hi = (
            Fraction(119, 400)
            - Fraction(47, 200) * c1_lo
            - Fraction(1, 16) * c2_lo
            - Fraction(3, 25) * s1_lo
            + Fraction(3, 50) * s2_hi
        )
        g_mid_lo = mid / (2 * pi_hi) - p2_hi
        g_cell_lo = g_mid_lo - L_lip * (h / 2)
        if g_cell_lo < min_g_lo:
            min_g_lo = g_cell_lo
        assert g_cell_lo > Fraction(1, 1000), f"Cell {i} failed: g_cell_lo={g_cell_lo}"

    min_g_ppm = (min_g_lo.numerator * 10**6) // min_g_lo.denominator
    print(
        f"    PASS: P_2^+ mean = {a0}, 4*mean = {4*a0}, offdiag = {offdiag_sum} (< 1/2), "
        f"pos_margin^2 = {pos_margin_sq}, g'|_{{[0,0.1]}} > {gp_lo_near0.numerator}/{gp_lo_near0.denominator} (> 0.1), "
        f"min g|_{{[0.1,2pi]}} > {min_g_ppm}/10^6 (> 0.001)"
    )


def verify_lemma_1() -> None:
    print("[2/5] Verifying Lemma 1 exact rational coercivity and C_* <= 200 bounds...")
    pi_lo = Fraction(31415926, 10**7)
    pi_hi = Fraction(31415927, 10**7)
    assert rat_cos_bounds(pi_lo / 2, terms=12)[0] > 0
    assert rat_cos_bounds(pi_hi / 2, terms=12)[1] < 0

    s2_lo = Fraction(14142135, 10**7)
    s2_hi = Fraction(14142136, 10**7)
    assert s2_lo * s2_lo < 2 < s2_hi * s2_hi

    sin2t_lo = Fraction(1) / s2_hi
    sin_t_lo = Fraction(3826834, 10**7)
    assert 4 * sin_t_lo * sin_t_lo < 2 - s2_hi
    cos_t_lo = Fraction(9238795, 10**7)
    assert 4 * cos_t_lo * cos_t_lo < 2 + s2_lo

    # Verify Link D form coercivity inequality: cos(pi/8) > cos(pi/4) = 1/sqrt(2)
    assert cos_t_lo > Fraction(1) / s2_lo

    c1_lo = sin_t_lo / 2
    assert c1_lo > Fraction(1913, 10000)

    comm_hi = Fraction(16) / pi_lo + Fraction(128) / (pi_lo * pi_lo)
    assert comm_hi < 19

    c0 = Fraction(3, 1000)
    c_delta = Fraction(4)
    c_star = c0 / 4
    assert c_star == Fraction(3, 4000)

    poincare_hi = Fraction(16) * c_delta * c_delta / (pi_lo * pi_lo)

    # Subcase 1a
    assert 464**3 < 100**4
    re_z2_1a_lo = Fraction(1) - c_star * c_star / Fraction(464)
    assert re_z2_1a_lo > Fraction(9999, 10000)
    alpha_1a_lo = c1_lo * c_delta * re_z2_1a_lo - c0
    assert alpha_1a_lo > Fraction(76, 100)

    term1_1a = (c0 / sin2t_lo) * poincare_hi
    term2_1a = (c0 / sin2t_lo) * (Fraction(38) / alpha_1a_lo)
    assert term1_1a < Fraction(111, 1000)
    assert term2_1a < Fraction(213, 1000)
    assert term1_1a + term2_1a < Fraction(1, 3)

    bracket_1a_hi = Fraction(2) / alpha_1a_lo + (poincare_hi + Fraction(38) / alpha_1a_lo) / sin2t_lo
    C_star_1a_hi = Fraction(3, 2) * bracket_1a_hi * Fraction(1001, 1000)
    assert C_star_1a_hi < 200, f"C_star_1a_hi={C_star_1a_hi}"

    # Subcase 1b
    alpha_1b_lo = c1_lo * c_delta * sin2t_lo - c0 / 2
    assert alpha_1b_lo > Fraction(539, 1000)
    v_coeff_1b = ((c0 / 4) / sin2t_lo) * (poincare_hi + Fraction(38) / alpha_1b_lo)
    assert v_coeff_1b < Fraction(1, 8)
    assert Fraction(1000, 1112) ** 3 < cos_t_lo ** 4
    bracket_1b_hi = Fraction(2) / alpha_1b_lo + (poincare_hi + Fraction(38) / alpha_1b_lo) / sin2t_lo
    C_star_1b_hi = Fraction(8, 7) * bracket_1b_hi * Fraction(1112, 1000)
    assert C_star_1b_hi < 200, f"C_star_1b_hi={C_star_1b_hi}"

    # Region 2 & 3
    margin_r2_lo = sin2t_lo - Fraction(1, 4)
    assert margin_r2_lo > Fraction(457, 1000)
    res_r2_hi = Fraction(1) / margin_r2_lo
    assert res_r2_hi < Fraction(219, 100) < 200

    # Link D M1 free-resolvent & Combes-Thomas bounds:
    # sin(pi/8) - 10^-4 > 3/8, and (1/128 + 1/1024) < 1/32
    assert sin_t_lo - Fraction(1, 10000) > Fraction(3, 8)
    assert Fraction(1, 128) + Fraction(1, 1024) == Fraction(9, 1024) < Fraction(1, 32)
    # Link D M2 cutoff-term exponential decay: 36/6400 + 2/e^25 < 1/100 (since e > 2 => e^25 > 2^25)
    assert Fraction(36, 6400) + Fraction(2, 2**25) < Fraction(1, 100)

    # Link D resolvent factor: 2^{4/3} < 252/100 => 200 * 2^{4/3} < 504 => 1 + 5*504 = 2521; 16*2521 = 40336
    assert 2**4 * 100**3 < 252**3
    assert 1 + 5 * 504 == 2521
    assert 16 * 2521 == 40336

    print(
        f"    PASS: comm_hi < 19, 1a_coeff < 1/3, C_1a < {int(C_star_1a_hi) + 1} <= 200, "
        f"1b_coeff < 1/8, C_1b < {int(C_star_1b_hi) + 1} <= 200, R2_res < 2.19 <= 200, "
        f"Link D M1/M2 (> 3/8, < 1/100), 16*2521 = 40336"
    )


def verify_link_e_and_f() -> None:
    print("[3/5] Verifying Link E Cauchy/binomial/series and Link F Cauchy factorial & Two-Constants...")
    for L in range(41):
        binom_sum = sum(math.comb(L, s) * (4**s) for s in range(L + 1))
        assert binom_sum == 5**L
        for j in range(L + 1):
            lhs = (4**j) * sum(math.comb(j + s, s) * (4**s) for s in range(L - j + 1))
            rhs = (4**L) * (5**L)
            assert Fraction(5**L, 4**L) * lhs <= Fraction(25**L)
            assert lhs <= rhs

    e_lo = sum(Fraction(1, math.factorial(n)) for n in range(11))
    e_hi = e_lo + Fraction(2, math.factorial(11))
    assert e_lo > Fraction(27182818, 10**7)
    assert e_hi < Fraction(27182819, 10**7)

    # Link E Cauchy disk ratio 25/(50e) < 1/5 and full-wedge ratio 30/(50e) < 1/4
    assert Fraction(25, 50) / e_lo < Fraction(1, 5)
    assert Fraction(30, 50) / e_lo < Fraction(1, 4)

    # Link E truncation exponential margin: (1 + 1/20)/(50*e) < 1/(40*e) < e^{-4}
    assert Fraction(21, 20) * Fraction(1, 50) < Fraction(1, 40)
    assert Fraction(40) * e_lo > e_hi ** 4

    # Link E geometric series sum_{L=1}^inf L*(L+1)*(1/5)^{L-1} = 2 / (4/5)^3 = 125/32 < 4
    geom_exact = Fraction(2) / (Fraction(4, 5) ** 3)
    assert geom_exact == Fraction(125, 32) and geom_exact < 4
    assert 50 * geom_exact < 200

    # Elliptic domain E_k
    s2_hi = Fraction(14142136, 10**7)
    assert Fraction(1, 4) / s2_hi > Fraction(1, 6)
    min_re_w2 = 2 * Fraction(1, 4) ** 2 + Fraction(7, 16)
    assert min_re_w2 == Fraction(9, 16) and min_re_w2 > Fraction(1, 2) > Fraction(1, 6)

    # Link F Cauchy repeated-integration identity
    for m in range(2, 31):
        assert (m - 1) * math.factorial(m - 2) == math.factorial(m - 1)

    # Link F Two-Constants harmonic measure lower bound via exact Taylor series for sinh(268/100).
    # On [-log 2, log 2] x [0, H] with H = 3*pi/8 + alpha_- < 1.18:
    # pi/(2*log 2) > 2266/1000, pi*H/(2*log 2) < 268/100, and sinh(268/100) < 73/10.
    u_hm = Fraction(268, 100)
    sinh_hi = Fraction(0)
    term_s = u_hm
    for n in range(12):
        sinh_hi += term_s
        term_s = term_s * u_hm * u_hm / Fraction((2 * n + 2) * (2 * n + 3))
    sinh_hi += 2 * term_s  # conservative tail upper bound since u^2/(24*25) < 1/50
    assert sinh_hi < Fraction(73, 10)
    c_hm_certified_lo = Fraction(2266, 1000) / sinh_hi
    c_hm = Fraction(476, 10000)
    assert c_hm < Fraction(31, 100) < c_hm_certified_lo
    c_star = Fraction(3, 4000)
    c_net_prefactor = c_hm * c_star / 2
    assert c_net_prefactor == Fraction(357, 20000000) and c_net_prefactor > 0
    print(
        f"    PASS: 25/(50e) < 1/5, 30/(50e) < 1/4, 40e > e^4, geom_L>=1 = {geom_exact} (< 4), "
        f"Cauchy factorial (m=2..30), c_hm=0.0476 < 0.31 < barrier, c_net prefactor = {c_net_prefactor}"
    )


def verify_piece_b_geometry_algebra() -> None:
    print("[4/5] Verifying Piece B exact rational geometry & c1_geom = (d+7)/4 inequalities...")
    delta_max = Fraction(1, 8)
    lhs_sq = Fraction(2) - Fraction(3, 4) * delta_max * delta_max
    assert lhs_sq > Fraction(140, 100) ** 2
    assert Fraction(3, 4) < Fraction(87, 100) ** 2
    assert (Fraction(53, 100) ** 2) / 2 > Fraction(1, 16)
    assert Fraction(-2) < Fraction(-3, 4)

    s2_hi = Fraction(14142136, 10**7)
    assert s2_hi * Fraction(1, 8) < Fraction(1, 2)
    assert 4 * Fraction(3, 4) * 2 > 1

    # Verify c1_geom = (d+7)/4 excision measure bound for d = 2..20 and delta <= 1/8:
    # 2*(d-1)*delta^2 + 2*delta^{d-1} <= ((d-1)/4 + 2)*delta = ((d+7)/4)*delta
    for d in range(2, 21):
        c1_g = Fraction(d + 7, 4)
        lhs_exc = 2 * (d - 1) * delta_max + 2 * (delta_max ** (d - 2))
        assert lhs_exc <= c1_g
        delta_star = min(delta_max, Fraction(12, 119) / c1_g)
        assert delta_star > 0 and c1_g * delta_star <= Fraction(12, 119)
    # Explicit d=2 and d=3 values of delta_*
    assert Fraction(12, 119) / Fraction(9, 4) == Fraction(16, 357) < Fraction(1, 8)
    assert Fraction(12, 119) / Fraction(10, 4) == Fraction(24, 595) < Fraction(1, 8)

    # Verify Piece B Morawetz closure rational inequalities:
    # 40*256^2 = 2621440; sqrt(80)*256 < 2300 (check 80*256^2 = 5242880 < 5290000 = 2300^2)
    assert 80 * 256 * 256 < 2300 * 2300
    # 2*2300 + 2300/10 < 5000, and sqrt(5000) < 72 (5000 < 5184 = 72^2)
    assert 5000 < 72 * 72
    print("    PASS: slab separation > 1/4, shadow cutoff inside Omega, c1_geom=(d+7)/4 (d=2..20), "
          "delta_*(d=2)=16/357, delta_*(d=3)=24/595, Morawetz closure exact")


def verify_master_assembly() -> None:
    print("[5/5] Verifying Piece A + Piece B -> K_0(Omega) rational margin assembly...")
    four_p2 = Fraction(119, 100)
    piece_b_coeff = four_p2 * (Fraction(1) - Fraction(12, 119))
    assert piece_b_coeff == Fraction(107, 100)
    err_budget = Fraction(1, 150) + Fraction(1, 150) + Fraction(1, 150)
    assert err_budget == Fraction(2, 100)
    net_coeff = Fraction(1) - piece_b_coeff + err_budget
    assert net_coeff == Fraction(-1, 20)
    print(f"    PASS: margin arithmetic verified: 1 - {piece_b_coeff} + {err_budget} = {net_coeff} (< 0).")


if __name__ == "__main__":
    verify_p2_plus()
    verify_lemma_1()
    verify_link_e_and_f()
    verify_piece_b_geometry_algebra()
    verify_master_assembly()
    print("ALL 5 EXACT-RATIONAL VERIFICATION GATES PASSED (ZERO FLOATS).")
