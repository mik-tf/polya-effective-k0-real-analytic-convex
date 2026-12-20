#!/usr/bin/env python3
"""
Independent numerical corroboration (double precision; evidence only) of the
geometric, complex-scaling, mirror-law/shadow Gaussian-beam bounds, and full
5-component effective threshold K_0(Omega) on 6 concrete 2D/3D real-analytic
strictly convex test bodies:
  - 2D Unit Disk (x^2 + y^2 < 1)
  - 2D Ellipse (a=1, b=0.7)
  - 2D Ellipse (a=1, b=0.5)
  - 2D Strictly Convex Analytic Quartic Oval (x^4 + y^4 + 0.5*(x^2 + y^2) < 1)
  - 3D Unit Ball (x^2 + y^2 + z^2 < 1)
  - 3D Triaxial Ellipsoid (a=1, b=0.8, c=0.6)

Pure Python standard library (zero external dependencies).
"""

import cmath
import math


def verify_mirror_law_and_shadow() -> None:
    print("[1/3] Verifying Piece B mirror-law (double curvature phase) vs single-phase & shadow cancellation...")
    kappa = 0.7 / 1.0**2
    c3 = 0.25
    alpha0 = 0.9
    s_a = math.sin(alpha0)
    c_a = math.cos(alpha0)
    R_max = 1.0

    def eval_beam_residual(k: float, mult: float) -> float:
        N_u = 181
        U_max = 8.0 / math.sqrt(k)
        du = 2.0 * U_max / (N_u - 1)
        N_th = 141
        th_half = 6.0 / math.sqrt(k * R_max)
        dth = 2.0 * th_half / (N_th - 1)
        A_k = (k * R_max / math.pi) ** 0.25
        pref_in = math.sqrt(k / (2.0 * math.pi))

        def v_in(u: float, xd: float) -> complex:
            acc = 0.0j
            for j in range(N_th):
                d = -th_half + j * dth
                th = -alpha0 + d
                w1, w2 = math.cos(th), math.sin(th)
                phi = A_k * math.exp(-0.5 * k * R_max * d * d)
                acc += cmath.exp(1j * k * (u * w1 + xd * w2)) * phi
            return pref_in * acc * dth

        N_f = 320
        Uf_max = 10.0 / math.sqrt(k)
        duf = 2.0 * Uf_max / N_f
        u_f = [-Uf_max + (m + 0.5) * duf for m in range(N_f)]
        f_vals = []
        for u in u_f:
            vin0 = v_in(u, 0.0)
            phase = mult * k * s_a * (0.5 * kappa * u * u)
            f_vals.append(-vin0 * cmath.exp(1j * phase))

        xi_center = k * c_a
        xi_half = min(0.35 * k, 8.0 * math.sqrt(k) * (1.0 + kappa / s_a))
        xi_lo = max(-0.98 * k, xi_center - xi_half)
        xi_hi = min(0.98 * k, xi_center + xi_half)
        N_xi = 361
        dxi = (xi_hi - xi_lo) / (N_xi - 1)
        xi_grid = [xi_lo + m * dxi for m in range(N_xi)]
        f_hat = []
        for xi in xi_grid:
            s = 0.0j
            for m in range(N_f):
                s += f_vals[m] * cmath.exp(-1j * xi * u_f[m])
            f_hat.append(s * duf)

        l2_err_sq = 0.0
        for i in range(N_u):
            u = -U_max + i * du
            h = -0.5 * kappa * u * u + c3 * (u**3)
            vin_h = v_in(u, h)
            vref_h = 0.0j
            for m, xi in enumerate(xi_grid):
                kz = math.sqrt(k * k - xi * xi)
                vref_h += cmath.exp(1j * (u * xi + h * kz)) * f_hat[m]
            vref_h *= dxi / (2.0 * math.pi)
            diff = vin_h + vref_h
            l2_err_sq += abs(diff) ** 2 * du
        return math.sqrt(l2_err_sq)

    ks = [40.0, 80.0, 160.0, 320.0]
    errs_double = []
    errs_single = []
    for k in ks:
        e2 = eval_beam_residual(k, mult=2.0)
        e1 = eval_beam_residual(k, mult=1.0)
        errs_double.append(e2)
        errs_single.append(e1)
        print(f"    k={k:5.1f}: mirror-law (mult=2) ||w||_L2 = {e2:.5f} (k^(1/2)*err = {e2*math.sqrt(k):.4f}) | "
              f"single-phase (mult=1) ||w||_L2 = {e1:.5f}")

    decay_ratio = errs_double[-1] / errs_double[0]
    assert decay_ratio < 0.45, f"Expected ~k^(-1/2) decay, got ratio {decay_ratio}"
    assert errs_single[-1] > 0.30, f"Expected single-phase O(1) failure, got {errs_single[-1]}"
    print(f"    PASS: mirror-law decays at O(k^(-1/2)) (8x k ratio = {decay_ratio:.4f} vs 1/sqrt(8)=0.3536); "
          f"single-phase stalls at O(1) ({errs_single[-1]:.4f}).")


def verify_lie_ball_containment() -> None:
    print("[2/3] Verifying Link A Lie-ball containment |x_im|/dist(x_re, dOmega) < 1 on 2D ellipse & 3D ellipsoid...")
    theta = math.pi / 8.0
    ct, st = math.cos(theta), math.sin(theta)

    def psi(r: float, R1: float) -> float:
        if r <= R1:
            return 1.0
        if r >= 2.0 * R1:
            return 0.0
        u = (r - R1) / R1
        return 1.0 - (10.0 * u**3 - 15.0 * u**4 + 6.0 * u**5)

    a, b = 1.0, 0.5
    R1 = 20.0 * max(a, a * a / b)
    max_ratio_2d = 0.0
    for i in range(120):
        t = 2.0 * math.pi * i / 120.0
        yx, yy = a * math.cos(t), b * math.sin(t)
        nx, ny = math.cos(t) / a, math.sin(t) / b
        nrm = math.hypot(nx, ny)
        nx /= nrm
        ny /= nrm
        for r in [0.05, 0.5, 5.0, R1, 1.25 * R1, 1.5 * R1, 1.75 * R1, 2.0 * R1, 5.0 * R1]:
            xx, xy = yx + r * nx, yy + r * ny
            p = psi(r, R1)
            re_x = ct * xx + p * (1.0 - ct) * yx
            re_y = ct * xy + p * (1.0 - ct) * yy
            im_x = st * xx - p * st * yx
            im_y = st * xy - p * st * yy
            im_norm = math.hypot(im_x, im_y)
            dist_lb = (re_x - yx) * nx + (re_y - yy) * ny
            ratio = im_norm / dist_lb
            if ratio > max_ratio_2d:
                max_ratio_2d = ratio
    assert max_ratio_2d < 0.45, f"2D Lie-ball ratio {max_ratio_2d}"

    a3, b3, c3 = 1.0, 0.8, 0.6
    R1_3 = 20.0 * max(a3, a3 * a3 / c3)
    max_ratio_3d = 0.0
    for i in range(25):
        ph = math.pi * (i + 0.5) / 25.0
        for j in range(40):
            th = 2.0 * math.pi * j / 40.0
            yx = a3 * math.sin(ph) * math.cos(th)
            yy = b3 * math.sin(ph) * math.sin(th)
            yz = c3 * math.cos(ph)
            nx, ny, nz = yx / (a3 * a3), yy / (b3 * b3), yz / (c3 * c3)
            nrm = math.sqrt(nx * nx + ny * ny + nz * nz)
            nx, ny, nz = nx / nrm, ny / nrm, nz / nrm
            for r in [0.1, 2.0, R1_3, 1.5 * R1_3, 2.0 * R1_3, 4.0 * R1_3]:
                xx, xy, xz = yx + r * nx, yy + r * ny, yz + r * nz
                p = psi(r, R1_3)
                re_x = ct * xx + p * (1.0 - ct) * yx
                re_y = ct * xy + p * (1.0 - ct) * yy
                re_z = ct * xz + p * (1.0 - ct) * yz
                im_x = st * xx - p * st * yx
                im_y = st * xy - p * st * yy
                im_z = st * xz - p * st * yz
                im_norm = math.sqrt(im_x * im_x + im_y * im_y + im_z * im_z)
                dist_lb = (re_x - yx) * nx + (re_y - yy) * ny + (re_z - yz) * nz
                ratio = im_norm / dist_lb
                if ratio > max_ratio_3d:
                    max_ratio_3d = ratio
    assert max_ratio_3d < 0.45, f"3D Lie-ball ratio {max_ratio_3d}"
    print(f"    PASS: max |x_im|/dist(x_re, dOmega) = {max_ratio_2d:.4f} (2D ellipse), "
          f"{max_ratio_3d:.4f} (3D triaxial ellipsoid) < 0.45 < 1.0")


def evaluate_explicit_k0_table() -> None:
    print("[3/3] Evaluating complete 5-component effective upper bound log10(K_0(Omega)) on 6 test bodies...")
    # Independently corroborate non-trivial geometric integrals (midpoint rule, evidence only;
    # certified outward-rounded enclosures are proved in code/certify_effective_k0_c99.c).
    def quartic_oval_midpoints() -> tuple[float, float]:
        N = 4096
        dth = (math.pi / 4.0) / N
        vol_oct = 0.0
        per_oct = 0.0
        for i in range(N):
            th = (i + 0.5) * dth
            A = 1.0 - 0.5 * (math.sin(2.0 * th) ** 2)
            S = math.sqrt(1.0 + 16.0 * A)
            r2 = (S - 1.0) / (4.0 * A)
            r = math.sqrt(r2)
            Ap = 4.0 * math.cos(th) * math.sin(th) * (math.sin(th) ** 2 - math.cos(th) ** 2)
            rp = -Ap * (r**3) / S
            vol_oct += 0.5 * r2 * dth
            per_oct += math.hypot(r, rp) * dth
        return 8.0 * vol_oct, 8.0 * per_oct

    def ellipsoid_area_midpoint(a: float, b: float, c: float) -> float:
        N = 128
        dp = (math.pi / 2.0) / N
        dt = (math.pi / 2.0) / N
        acc = 0.0
        for i in range(N):
            ph = (i + 0.5) * dp
            sp, cp = math.sin(ph), math.cos(ph)
            for j in range(N):
                th = (j + 0.5) * dt
                st, ct = math.sin(th), math.cos(th)
                rad = (b * c * sp * ct) ** 2 + (a * c * sp * st) ** 2 + (a * b * cp) ** 2
                acc += math.sqrt(rad) * sp * dp * dt
        return 8.0 * acc

    q_vol, q_per = quartic_oval_midpoints()
    e3_area = ellipsoid_area_midpoint(1.0, 0.8, 0.6)
    assert 2.7608 <= q_vol <= 2.7639 and 5.9741 <= q_per <= 5.9786
    assert 7.7607 <= e3_area <= 8.1967

    # Certified conservative parameter tuples matching code/certify_effective_k0_c99.c
    bodies = [
        ("2D Unit Disk (r=1)", 2, math.pi, 2 * math.pi, 1.0, 1.0, 1.0, 1.0, 0.0, 0.0, 0.50, 1.0 - math.sqrt(0.75)),
        ("2D Ellipse (1, 0.7)", 2, math.pi * 0.7, 5.3824, 0.7, 1.0, 0.7, 100.0 / 49.0, 2.16, 13.05, 0.30, 0.1010),
        ("2D Ellipse (1, 0.5)", 2, math.pi * 0.5, 4.8442, 0.5, 1.0, 0.5, 4.0, 10.74, 144.05, 0.20, 0.0940),
        ("2D Quartic Oval", 2, q_vol, q_per, math.sqrt((math.sqrt(17.0) - 1.0) / 4.0), 1.0, 0.2745, 2.3454, 5.40, 52.80, 0.15, 0.2500),
        ("3D Unit Ball (r=1)", 3, 4.0 * math.pi / 3.0, 4.0 * math.pi, 1.0, 1.0, 1.0, 1.0, 0.0, 0.0, 0.50, 1.0 - math.sqrt(0.5)),
        ("3D Ellipsoid (1, 0.8, 0.6)", 3, 4.0 * math.pi * 0.48 / 3.0, e3_area, 0.6, 1.0, 0.6, 25.0 / 9.0, 200.0 / 27.0, 12550.0 / 81.0, 0.15, 0.0913),
    ]

    c0 = 3e-3
    c_star = 7.5e-4
    c_hm = 0.0476
    print(f"    {'Body':<28} {'d':>2} {'10K_1':>7} {'K_B':>7} {'K_init+e':>9} {'K_A,err':>8} {'K_B,err':>8} {'log10(K0)':>10}")
    for name, d, vol, area, r_in, R_max, k_min, k_max, M1, M2, rho, M_h in bodies:
        m = d // 2 + 1
        omega_d = (math.pi ** (d / 2.0)) / math.gamma(d / 2.0 + 1.0)
        omega_dm1 = (math.pi ** ((d - 1) / 2.0)) / math.gamma((d - 1) / 2.0 + 1.0)
        b_d = omega_dm1 / (4.0 * (2.0 * math.pi) ** (d - 1))

        R1 = 20.0 * max(R_max, 1.0 / k_min)
        C_V = 16.0 * (d**3) * (k_max**2 + (M1 / k_min) ** 2 + M2 / k_min + 4.0 / (R1**2))
        alpha_ct = 1.0 / (20.0 * d)
        A2 = 32.0 * (d**1.5) * (1.0 + M_h / rho) / (alpha_ct * math.e * rho)
        r2 = min(rho / 4.0, 1.0 / (4.0 * k_max), rho / (32.0 * (1.0 + M_h / rho)))

        K1 = max(
            100.0 * k_max,
            16.0 * d * k_max,
            (4.0 * C_V / (c0 * (k_min ** (2.0 / 3.0)))) ** 0.75,
            200.0 * math.e * A2 * (2 * m + d + 2),
        )
        l_10K1 = math.log10(10.0 * K1)

        c_an = min(1.0 / (50.0 * math.e * A2), r2 / 16.0)
        c_net = 0.5 * c_hm * c_star * (k_min ** (2.0 / 3.0)) * c_an

        C_minus = 4.0 * m * omega_d * ((4.0 * R1) ** d) * (40336.0**m) * (k_min ** (-2.0 * m / 3.0))
        C_0 = 640.0 * d * (2.0 ** (2 * m + d)) * (6.0**m) * (omega_d / omega_dm1) * math.factorial(d) * ((80.0 * d) ** d) * area
        C_plus_star = 4.0 * C_0 + 120.0 * m * omega_d * ((3.0 * R_max) ** d) * (24.0**m) / r2
        C_0_star = vol * (2.0 ** (2 * m - d)) + 3.0 * ((2.5) ** (2 * m + 1 - d)) * C_0 / (10.0 * K1)
        C_2 = (
            (2.0**m) * math.factorial(m - 1) * ((1.25) ** (2 * m + 1 - d)) * 200.0 * A2 * C_0
            + 0.5 * (d - 1) * b_d * area * (A2**2) / (10.0 * K1)
        )
        C_A = C_2 if d == 2 else C_2 / (d - 2.0)

        C_TC = max(C_minus + C_0_star * (k_min ** (-2.0 * m / 3.0)), C_plus_star * (k_min ** (-2.0 * m / 3.0)) / (10.0 * K1))
        C_3 = (m - 1) * (2.0 ** (m - 1)) * C_TC

        C_G = 1.0 + (2.0 ** (d - 1)) * (d * math.sqrt(math.pi) / 2000.0 + d * math.gamma(d / 2.0) / (2.0 * (1000.0**d)))
        C_init = math.e * omega_d * C_G / ((4.0 * math.pi) ** (d / 2.0)) * ((10.0 * R_max * K1) ** d)
        p_exp = 3 * d + 2 * m
        log10_C_exp = math.log10(3.0 * C_3) + math.lgamma(p_exp) / math.log(10.0) - p_exp * math.log10(c_net)
        log10_C_init = math.log10(C_init)
        log10_sum_ie = max(log10_C_exp, log10_C_init) + math.log10(1.0 + 10.0 ** (-abs(log10_C_exp - log10_C_init)))
        l_K_ie = (log10_sum_ie + math.log10(150.0 / (b_d * area))) / (d - 1.0)

        if d == 2:
            l_K_Aerr = math.log10(R_max) + 2.0 * math.log10(150.0 * C_A / (b_d * area))
        else:
            l_K_Aerr = math.log10(150.0 * C_A / (b_d * area))

        c1_geom = (d + 7.0) / 4.0
        delta_star = min(1.0 / 8.0, 12.0 / (119.0 * c1_geom))
        M_ibp = 3 * d + 13
        K_B = max(
            (524288.0 * d * M_ibp * ((k_max * R_max) ** 2) / (delta_star**4)) ** 4,
            (M1 * (R_max**2) / delta_star) ** 4,
            (delta_star ** (-d / 3.0)),
        ) / R_max
        l_K_B = math.log10(K_B)

        C_dloc = (4096.0 * (d**1.5) / (delta_star**3.5)) * ((k_max * R_max) ** 2 + M1 * (R_max**2))
        C_GB = 74.0 * math.sqrt(R_max / (r_in * delta_star)) * C_dloc
        K_Berr = ((1350.0 * C_GB) ** 2) / R_max
        l_K_Berr = math.log10(K_Berr)

        l_K0 = max(l_10K1, l_K_B, l_K_ie, l_K_Aerr, l_K_Berr)
        assert all(math.isfinite(x) for x in [l_10K1, l_K_B, l_K_ie, l_K_Aerr, l_K_Berr, l_K0])
        print(f"    {name:<28} {d:>2} {l_10K1:>7.2f} {l_K_B:>7.2f} {l_K_ie:>9.2f} {l_K_Aerr:>8.2f} {l_K_Berr:>8.2f} {l_K0:>10.2f}")
    print("    PASS: All 6 test bodies yield complete, fully expanded 5-component upper bounds K_0(Omega).")


if __name__ == "__main__":
    verify_mirror_law_and_shadow()
    verify_lie_ball_containment()
    evaluate_explicit_k0_table()
    print("ALL GEOMETRY & BEAM NUMERICAL VERIFICATIONS PASSED.")
