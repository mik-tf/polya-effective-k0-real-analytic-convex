#!/usr/bin/env python3
"""Generate all 4 publication vector PDF figures for the manuscript and companion intro.

Figures are rendered at exact 1:1 print width (6.15 in, placed at 0.98\\linewidth on a
451 pt text block) with >= 9.0 pt serif typography so every label, tick, legend, and
annotation prints cleanly with zero downscaling and zero collisions.
"""
from pathlib import Path
import math
import re
import shutil
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle, Wedge, Polygon
from matplotlib.ticker import NullFormatter

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
INTRO_FIG_DIR = ROOT / "intro" / "figures"
RES_DIR = ROOT / "results"
FIG_DIR.mkdir(parents=True, exist_ok=True)
INTRO_FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 9.8,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 9.0,
    "ytick.labelsize": 9.0,
    "legend.fontsize": 8.4,
    "axes.linewidth": 0.85,
    "grid.linewidth": 0.45,
    "grid.alpha": 0.35,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "mathtext.fontset": "cm",
})

NAVY = "#1B365D"
TEAL = "#0E7C7B"
CRIMSON = "#B83A4B"
AMBER = "#C26D0A"
SLATE = "#475569"
LIGHT_TEAL = "#CCFBF1"
LIGHT_BLUE = "#DBEAFE"
LIGHT_AMBER = "#FEF3C7"
LIGHT_CRIMSON = "#FEE2E2"


def p2_plus_rad(t):
    return (1.0 - np.cos(t)) * (9.0 / 25.0 + (1.0 / 8.0) * np.cos(t) - (3.0 / 25.0) * np.sin(t))


def bessel_jy_int(n, t):
    def j_series(m, x):
        s = 0.0
        term = (0.5 * x) ** m / math.factorial(m)
        for k in range(1, 55):
            s += term
            term *= -0.25 * x * x / (k * (k + m))
            if abs(term) < 1e-16 * max(1.0, abs(s)):
                break
        return s + term

    gamma_e = 0.5772156649015328606

    def y0_series(x):
        j0v = j_series(0, x)
        s = 0.0
        h = 0.0
        term = 1.0
        for k in range(1, 55):
            h += 1.0 / k
            term *= -0.25 * x * x / (k * k)
            s += term * h
            if abs(term * h) < 1e-16:
                break
        return (2.0 / math.pi) * ((math.log(0.5 * x) + gamma_e) * j0v - s)

    def y1_series(x):
        j1v = j_series(1, x)
        s = -1.0 / x
        h_k = 0.0
        h_kp1 = 1.0
        term = 0.5 * x
        acc = term * (h_k + h_kp1)
        for k in range(1, 55):
            h_k += 1.0 / k
            h_kp1 += 1.0 / (k + 1)
            term *= -0.25 * x * x / (k * (k + 1))
            acc += term * (h_k + h_kp1)
            if abs(term * (h_k + h_kp1)) < 1e-16:
                break
        return (2.0 / math.pi) * ((math.log(0.5 * x) + gamma_e) * j1v - 0.5 * acc) + (2.0 / math.pi) * s

    j0 = j_series(0, t)
    j1 = j_series(1, t)
    y0 = y0_series(t)
    y1 = y1_series(t)
    if n == 0:
        return j0, y0, -j1, -y1
    if n == 1:
        return j1, y1, j0 - j1 / t, y0 - y1 / t
    jm1, jc = j0, j1
    ym1, yc = y0, y1
    for k in range(1, n):
        jn = (2.0 * k / t) * jc - jm1
        yn = (2.0 * k / t) * yc - ym1
        jm1, jc = jc, jn
        ym1, yc = yc, yn
    return jc, yc, jm1 - n * jc / t, ym1 - n * yc / t


def bessel_jy_half(m, t):
    pref = math.sqrt(2.0 / (math.pi * t))
    s, c = math.sin(t), math.cos(t)
    j0h = pref * s
    y0h = -pref * c
    j1h = pref * (s / t - c)
    y1h = pref * (-c / t - s)
    if m == 0:
        return j0h, y0h, -j1h + 0.5 * j0h / t, -y1h + 0.5 * y0h / t
    if m == 1:
        return j1h, y1h, j0h - 1.5 * j1h / t, y0h - 1.5 * y1h / t
    jm1, jc = j0h, j1h
    ym1, yc = y0h, y1h
    for k in range(1, m):
        nu = k + 0.5
        jn = (2.0 * nu / t) * jc - jm1
        yn = (2.0 * nu / t) * yc - ym1
        jm1, jc = jc, jn
        ym1, yc = yc, yn
    nu_m = m + 0.5
    return jc, yc, jm1 - nu_m * jc / t, ym1 - nu_m * yc / t


def fig1_wedge_two_constants():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.15, 2.95), gridspec_kw={"width_ratios": [1.14, 1.00]})

    r_in, r_out = 0.5, 2.0
    alpha_minus_deg = 12.0
    top_deg = 67.5

    # Exact uniform elliptic region E_k = {1/2 <= |z|/k <= 2, Im z > 0, Re(-z^2) >= k^2/6}
    x_in_e = math.sqrt(1.0 / 24.0)
    y_in_e = math.sqrt(5.0 / 24.0)
    x_out_e = math.sqrt(23.0 / 12.0)
    y_out_e = math.sqrt(25.0 / 12.0)
    th_out_r = math.atan2(y_out_e, x_out_e)
    th_out_l = math.pi - th_out_r
    th_in_r = math.atan2(y_in_e, x_in_e)
    th_in_l = math.pi - th_in_r

    t_outer = np.linspace(th_out_r, th_out_l, 120)
    x_hyp_l = np.linspace(-x_out_e, -x_in_e, 60)
    y_hyp_l = np.sqrt(x_hyp_l ** 2 + 1.0 / 6.0)
    t_inner = np.linspace(th_in_l, th_in_r, 80)
    x_hyp_r = np.linspace(x_in_e, x_out_e, 60)
    y_hyp_r = np.sqrt(x_hyp_r ** 2 + 1.0 / 6.0)

    ek_x = np.concatenate([r_out * np.cos(t_outer), x_hyp_l, r_in * np.cos(t_inner), x_hyp_r])
    ek_y = np.concatenate([r_out * np.sin(t_outer), y_hyp_l, r_in * np.sin(t_inner), y_hyp_r])
    ek_pts = np.column_stack([ek_x, ek_y])

    ax1.add_patch(Polygon(ek_pts, closed=True, facecolor="#E0F2FE", edgecolor=TEAL,
                          lw=0.95, ls="-.", alpha=0.58, zorder=1))
    ax1.add_patch(Wedge((0, 0), r_out, top_deg, 90.0, width=r_out - r_in,
                        facecolor=LIGHT_TEAL, edgecolor=TEAL, lw=1.1, alpha=0.85, zorder=2))
    ax1.add_patch(Wedge((0, 0), r_out, -alpha_minus_deg, top_deg, width=r_out - r_in,
                        facecolor=LIGHT_BLUE, edgecolor=NAVY, lw=1.05, alpha=0.55, zorder=1))
    ax1.add_patch(Wedge((0, 0), r_out, -alpha_minus_deg, 0.0, width=r_out - r_in,
                        facecolor=LIGHT_AMBER, edgecolor=AMBER, lw=0.9, alpha=0.78, zorder=2))
    ax1.add_patch(Circle((0.0, 1.0), 0.25, facecolor="none", edgecolor=CRIMSON, lw=1.25, ls="--", zorder=4))

    ang_ess = -math.pi / 8.0
    ax1.plot([0, 2.22 * math.cos(ang_ess)], [0, 2.22 * math.sin(ang_ess)],
             color=CRIMSON, lw=1.25, ls=":", zorder=3)

    th_arc = np.linspace(math.pi / 2.0, 0.0, 100)
    ax1.plot(np.cos(th_arc), np.sin(th_arc), color=CRIMSON, lw=1.6, zorder=5)
    ax1.annotate("", xy=(1.0, 0.0), xytext=(0.985, 0.16),
                 arrowprops=dict(arrowstyle="-|>", color=CRIMSON, lw=1.4, shrinkA=0, shrinkB=0), zorder=6)

    ax1.axhline(0, color=SLATE, lw=0.7, zorder=0)
    ax1.axvline(0, color=SLATE, lw=0.7, zorder=0)
    ax1.plot([0, 2.04 * math.cos(math.radians(top_deg))], [0, 2.04 * math.sin(math.radians(top_deg))],
             color=TEAL, lw=1.0, ls="-", zorder=3)

    ax1.scatter([0.0, 1.0], [1.0, 0.0], color=[CRIMSON, NAVY], s=24, zorder=6)
    ax1.text(-0.56, 0.94, r"$ik$", color=CRIMSON, fontsize=8.3, fontweight="bold", zorder=7)
    ax1.text(1.08, 0.07, r"$k+i0$", color=NAVY, fontsize=8.3, fontweight="bold", zorder=7)
    ax1.text(0.14, 1.54, r"$W_k^{\mathrm{top}}$", color=TEAL, fontsize=8.7, fontweight="bold", zorder=7)
    ax1.text(-1.12, 1.50, r"$\mathcal{E}_k$", color=TEAL, fontsize=9.2, fontweight="bold", zorder=7)
    ax1.text(1.22, 0.80, r"$W_k^{\mathrm{interp}}$", color=NAVY, fontsize=8.5, fontweight="bold", zorder=7)
    ax1.text(-0.56, 1.30, r"$\mathcal{D}_k$", color=CRIMSON, fontsize=8.6, zorder=7)
    ax1.text(1.38, -0.26, r"$-\alpha_-$", color=AMBER, fontsize=8.4, zorder=7)
    ax1.text(-0.18, -0.89, r"ess. ray $e^{-i\pi/8}\mathbb{R}_+$", color=CRIMSON, fontsize=7.5, zorder=7)
    ax1.annotate(r"$\tau_0=-k^2$", xy=(0.76, 0.65), xytext=(1.02, 0.44),
                 arrowprops=dict(arrowstyle="-|>", color=CRIMSON, lw=0.85, shrinkA=1, shrinkB=2),
                 fontsize=7.5, color=CRIMSON, zorder=7)

    ax1.set_xlim(-1.54, 2.26)
    ax1.set_ylim(-0.98, 2.15)
    ax1.set_aspect("equal")
    ax1.set_xlabel(r"$\mathrm{Re}(z)/k$")
    ax1.set_ylabel(r"$\mathrm{Im}(z)/k$")
    ax1.set_title(r"(a) Spectral regions and arc", pad=6)
    ax1.grid(True)

    s_vals = np.linspace(1.0, 1.8, 200)
    net_exp = 1.0 / s_vals - 2.0 / 3.0
    ax2.axhline(0.0, color=SLATE, lw=0.9, ls="--")
    ax2.axvline(1.5, color=CRIMSON, lw=1.0, ls=":")
    ax2.fill_between(s_vals, np.maximum(net_exp, 0.0), 0.0, where=(s_vals <= 1.5),
                     color=LIGHT_TEAL, alpha=0.8)
    ax2.fill_between(s_vals, np.minimum(net_exp, 0.0), 0.0, where=(s_vals >= 1.5),
                     color=LIGHT_CRIMSON, alpha=0.7)
    ax2.plot(s_vals, net_exp, color=NAVY, lw=1.9)
    ax2.scatter([1.0, 1.5], [1.0 / 3.0, 0.0], color=[TEAL, CRIMSON], s=30, zorder=5)

    ax2.annotate(r"$s=1$: $e^{-c_{\mathrm{net}} k^{1/3}}$",
                 xy=(1.0, 1.0 / 3.0), xytext=(1.07, 0.365),
                 arrowprops=dict(arrowstyle="-|>", color=TEAL, lw=1.0, shrinkA=0, shrinkB=2),
                 fontsize=7.8, color=TEAL)
    ax2.annotate("Critical $s=3/2$\n(decay vanishes)",
                 xy=(1.5, 0.0), xytext=(1.53, 0.145),
                 arrowprops=dict(arrowstyle="-|>", color=CRIMSON, lw=1.0, shrinkA=1, shrinkB=2),
                 fontsize=7.4, color=CRIMSON, ha="left")
    ax2.text(1.53, -0.152, r"$C^\infty$ barrier ($s>3/2$)", fontsize=6.9, color=CRIMSON, ha="left")

    ax2.set_xlim(0.95, 2.12)
    ax2.set_ylim(-0.185, 0.45)
    ax2.set_xlabel(r"Boundary Gevrey index $s$")
    ax2.set_ylabel(r"Net exponent $1/s - 2/3$")
    ax2.set_title(r"(b) Net exponent vs. Gevrey $s$", pad=6)
    ax2.grid(True)

    fig.tight_layout(pad=0.95, w_pad=1.4)
    out = FIG_DIR / "fig1_wedge_two_constants.pdf"
    fig.savefig(out)
    shutil.copy2(out, INTRO_FIG_DIR / out.name)
    plt.close(fig)


def fig3_scaling_and_beams():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.15, 2.95), gridspec_kw={"width_ratios": [1.0, 1.12]})

    theta = math.pi / 8.0
    ct, st = math.cos(theta), math.sin(theta)
    a, b = 1.0, 0.5
    R1 = 40.0
    r_grid = np.linspace(0.05, 3.0 * R1, 240)
    ratios_max = []
    angles = np.linspace(0, 2.0 * math.pi, 90, endpoint=False)
    for r in r_grid:
        if r <= R1:
            p = 1.0
        elif r >= 2.0 * R1:
            p = 0.0
        else:
            u = (r - R1) / R1
            p = 1.0 - (10.0 * u**3 - 15.0 * u**4 + 6.0 * u**5)
        rmax = 0.0
        for t in angles:
            yx, yy = a * math.cos(t), b * math.sin(t)
            nx, ny = math.cos(t) / a, math.sin(t) / b
            nrm = math.hypot(nx, ny)
            nx /= nrm
            ny /= nrm
            xx, xy = yx + r * nx, yy + r * ny
            re_x = ct * xx + p * (1.0 - ct) * yx
            re_y = ct * xy + p * (1.0 - ct) * yy
            im_x = st * xx - p * st * yx
            im_y = st * xy - p * st * yy
            dist_lb = (re_x - yx) * nx + (re_y - yy) * ny
            val = math.hypot(im_x, im_y) / dist_lb
            if val > rmax:
                rmax = val
        ratios_max.append(rmax)

    x_axis = r_grid / R1
    ax1.axvspan(0.0, 1.0, color=LIGHT_TEAL, alpha=0.55)
    ax1.axvspan(1.0, 2.0, color=LIGHT_AMBER, alpha=0.55)
    ax1.axvspan(2.0, 3.0, color=LIGHT_BLUE, alpha=0.45)
    ax1.axhline(1.0, color=CRIMSON, lw=1.1, ls="--", label="Lie-ball limit (1.0)")
    ax1.plot(x_axis, ratios_max, color=NAVY, lw=2.0, label=r"Max ratio ($b=0.5$)", zorder=3)
    ax1.axhline(math.tan(theta), color=AMBER, lw=1.15, ls=":", label=r"$\tan(\pi/8)\approx 0.414$", zorder=4)

    ax1.text(0.5, 0.85, "Collar\n" + r"$r \leq R_1$", ha="center", fontsize=7.8, color=TEAL)
    ax1.text(1.5, 0.85, "Blend\n" + r"$[R_1, 2R_1]$", ha="center", fontsize=7.8, color=AMBER)
    ax1.text(2.5, 0.85, "Far field\n" + r"$e^{i\theta}x$", ha="center", fontsize=7.8, color=NAVY)
    ax1.set_xlim(0.0, 3.0)
    ax1.set_ylim(0.28, 1.08)
    ax1.set_xlabel(r"Normal distance $r / R_1$")
    ax1.set_ylabel(r"$|x_{\mathrm{im}}|/\mathrm{dist}(x_{\mathrm{re}},\partial\Omega)$")
    ax1.set_title(r"(a) Link A Lie-ball containment", pad=6)
    ax1.legend(loc="center right", bbox_to_anchor=(0.98, 0.56), frameon=True, framealpha=0.94, fontsize=7.4)
    ax1.grid(True)

    # Panel (b): Piece B convex ellipse, rolling ball, mirror & shadow cones cleanly inside frame
    ea, eb = 1.15, 0.78
    tt = np.linspace(0, 2 * np.pi, 240)
    ax2.fill(ea * np.cos(tt), eb * np.sin(tt), facecolor="#F1F5F9", edgecolor=NAVY, lw=1.55, zorder=2)

    # Pick entry point near upper-left so specular reflection goes cleanly up-right
    y_m = np.array([-0.42, eb * math.sqrt(1.0 - (0.42 / ea) ** 2)])
    n_m = np.array([y_m[0] / (ea * ea), y_m[1] / (eb * eb)])
    n_m /= np.linalg.norm(n_m)

    # Incoming ray direction going down-right at moderate angle so w_ref goes up-right!
    w0 = np.array([0.82, -math.sqrt(1.0 - 0.82**2)])
    A_q = (w0[0] / ea) ** 2 + (w0[1] / eb) ** 2
    B_q = 2.0 * (y_m[0] * w0[0] / (ea * ea) + y_m[1] * w0[1] / (eb * eb))
    t_exit = -B_q / A_q
    y_p = y_m + t_exit * w0
    p_mid = 0.5 * (y_m + y_p)
    w_ref = w0 - 2.0 * np.dot(w0, n_m) * n_m

    r_roll = (eb * eb) / ea
    c_m = y_m - r_roll * n_m
    ax2.add_patch(Circle(c_m, r_roll, facecolor=LIGHT_AMBER, edgecolor=AMBER, lw=0.9, ls="--", alpha=0.55, zorder=2))

    p_ref = y_m - 0.34 * w_ref
    d_ang = 0.16
    ang_ref = math.atan2(w_ref[1], w_ref[0])
    p_r1 = p_ref + 1.55 * np.array([math.cos(ang_ref - d_ang), math.sin(ang_ref - d_ang)])
    p_r2 = p_ref + 1.55 * np.array([math.cos(ang_ref + d_ang), math.sin(ang_ref + d_ang)])
    ax2.add_patch(Polygon([p_ref, p_r1, p_r2], closed=True, facecolor=LIGHT_TEAL, edgecolor=TEAL,
                          lw=0.8, ls="--", alpha=0.55, zorder=1))

    ang_sh = math.atan2(w0[1], w0[0])
    p_s1 = p_mid + 2.05 * np.array([math.cos(ang_sh - d_ang), math.sin(ang_sh - d_ang)])
    p_s2 = p_mid + 2.05 * np.array([math.cos(ang_sh + d_ang), math.sin(ang_sh + d_ang)])
    ax2.add_patch(Polygon([p_mid, p_s1, p_s2], closed=True, facecolor=LIGHT_BLUE, edgecolor=NAVY,
                          lw=0.8, ls="--", alpha=0.55, zorder=1))

    p_start = y_m - 1.25 * w0
    ax2.annotate("", xy=y_m, xytext=p_start,
                 arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=1.6, shrinkA=0, shrinkB=0), zorder=5)
    ax2.plot([y_m[0], y_p[0]], [y_m[1], y_p[1]], color=SLATE, lw=1.1, ls=":", zorder=4)
    ax2.annotate("", xy=y_m + 1.15 * w_ref, xytext=y_m,
                 arrowprops=dict(arrowstyle="-|>", color=TEAL, lw=1.6, shrinkA=0, shrinkB=0), zorder=5)
    ax2.annotate("", xy=y_p + 0.92 * w0, xytext=y_p,
                 arrowprops=dict(arrowstyle="-|>", color=CRIMSON, lw=1.5, ls="--", shrinkA=0, shrinkB=0), zorder=5)

    ax2.scatter([y_m[0], y_p[0], p_ref[0], p_mid[0]], [y_m[1], y_p[1], p_ref[1], p_mid[1]],
                color=[NAVY, CRIMSON, TEAL, NAVY], s=22, zorder=6)

    ax2.text(y_m[0] - 0.34, y_m[1] + 0.34, r"$y_-$", fontsize=8.6, fontweight="bold", color=NAVY, zorder=7)
    ax2.text(y_p[0] + 0.22, y_p[1] + 0.14, r"$y_+$", fontsize=8.6, fontweight="bold", color=CRIMSON, zorder=7)
    ax2.text(p_ref[0] + 0.10, p_ref[1] - 0.12, r"$p_{\mathrm{ref}}$", fontsize=8.0, color=TEAL, zorder=7)
    ax2.text(p_mid[0] - 0.05, p_mid[1] - 0.34, r"$p_{\mathrm{mid}}$", fontsize=8.0, color=NAVY, zorder=7)
    ax2.text(c_m[0] - 0.12, c_m[1] - 0.38, r"$B_-$", fontsize=8.4, color=AMBER, zorder=7)
    ax2.text(0.62, 1.40, r"$\chi_{\mathrm{ref}}$ cone", fontsize=8.2, color=TEAL, fontweight="bold", zorder=7)
    ax2.text(0.42, -1.04, r"$\chi_{\mathrm{sh}}$ cone", fontsize=8.2, color=NAVY, fontweight="bold", zorder=7)
    ax2.text(-1.72, 1.48, r"$v_z^{\mathrm{in}}$", fontsize=8.6, color=NAVY, zorder=7)
    ax2.text(0.45, 0.38, r"$\Omega$", fontsize=9.5, color=NAVY, fontweight="bold", zorder=7)

    ax2.set_xlim(-1.85, 2.25)
    ax2.set_ylim(-1.18, 1.82)
    ax2.set_aspect("equal")
    ax2.set_xticks([])
    ax2.set_yticks([])
    ax2.set_title(r"(b) Mirror and shadow conic cutoffs", pad=6)

    fig.tight_layout(pad=0.95, w_pad=1.2)
    out = FIG_DIR / "fig3_scaling_and_beams.pdf"
    fig.savefig(out)
    shutil.copy2(out, INTRO_FIG_DIR / out.name)
    plt.close(fig)


def fig2_minorant_and_hankel():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.15, 2.90), gridspec_kw={"width_ratios": [1.0, 1.05]})

    x = np.linspace(0.0, 0.999, 600)
    y_p2 = p2_plus_rad(2.0 * np.pi * x)
    ax1.fill_between(x, y_p2, x, color=LIGHT_TEAL, alpha=0.55, label=r"Gap $\{x\} - P_2^+(x) \geq 0$")
    ax1.plot(x, x, color=NAVY, lw=1.6, ls="--", label=r"Sawtooth $\{x\}$")
    ax1.plot(x, y_p2, color=TEAL, lw=1.9, label=r"$P_2^+(x) \geq 0$")
    ax1.axhline(119.0 / 400.0, color=CRIMSON, lw=1.1, ls=":", label=r"Mean $\bar P_2^+ = \frac{119}{400}$")

    t1, t2 = 1.2798 / (2 * math.pi), 3.6521 / (2 * math.pi)
    ax1.scatter([t1, t2], [p2_plus_rad(2 * math.pi * t1), p2_plus_rad(2 * math.pi * t2)],
                color=CRIMSON, s=22, zorder=5)
    ax1.annotate(r"min gap $0.00158$", xy=(t2, p2_plus_rad(2 * math.pi * t2)),
                 xytext=(0.24, 0.10),
                 arrowprops=dict(arrowstyle="-|>", color=CRIMSON, lw=0.95, shrinkA=0, shrinkB=2),
                 fontsize=7.9, color=CRIMSON)

    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.04, 1.04)
    ax1.set_xlabel(r"Phase variable $x \in [0, 1)$")
    ax1.set_ylabel("Value")
    ax1.set_title(r"(a) Minorant $P_2^+$ ($4\bar P_2^+ = 1.19$)", pad=6)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.4)
    ax1.grid(True)

    t_vals = np.linspace(1.0, 12.0, 120)
    curves = [
        (r"$\nu = 0$ ($d=2, \ell=0$)", "int", 0, CRIMSON, "-"),
        (r"$\nu = 1/2$ ($d=3, \ell=0$)", "half", 0, SLATE, "--"),
        (r"$\nu = 1$ ($d=4, \ell=0$)", "int", 1, TEAL, "-"),
        (r"$\nu = 3/2$ ($d=5, \ell=0$)", "half", 1, AMBER, "-"),
        (r"$\nu = 2$ ($d=6, \ell=0$)", "int", 2, NAVY, "-"),
    ]
    for lbl, kind, idx, col, ls in curves:
        ys = []
        for tv in t_vals:
            if kind == "int":
                j, y, _, _ = bessel_jy_int(idx, tv)
            else:
                j, y, _, _ = bessel_jy_half(idx, tv)
            ys.append(tv * (j * j + y * y))
        ax2.plot(t_vals, ys, color=col, lw=1.6, ls=ls, label=lbl)

    ax2.axhline(1.0 / math.pi, color=CRIMSON, lw=0.9, ls=":")
    ax2.text(4.8, 1.0 / math.pi + 0.045, r"Threshold $1/\pi \approx 0.318$", fontsize=7.8, color=CRIMSON)
    ax2.text(5.8, 2.0 / math.pi - 0.145, r"Limit $2/\pi \approx 0.637$", fontsize=7.8, color=SLATE)
    ax2.set_xlim(1.0, 12.0)
    ax2.set_ylim(0.22, 1.95)
    ax2.set_xlabel(r"Dimensionless radius $t = kR$")
    ax2.set_ylabel(r"$|f_\nu(t)|^2 = t\,|H_\nu^{(1)}(t)|^2$")
    ax2.set_title(r"(b) Hankel monotonicity ($t|H_\nu^{(1)}|^2$)", pad=6)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.2)
    ax2.grid(True)

    fig.tight_layout(pad=0.95, w_pad=1.3)
    out = FIG_DIR / "fig2_minorant_and_hankel.pdf"
    fig.savefig(out)
    plt.close(fig)


def fig4_beams_and_k0_bodies():
    txt_beam = (RES_DIR / "verify_effective_k0_geometries.txt").read_text(encoding="utf-8")
    txt_cert = (RES_DIR / "certify_effective_k0_c99.txt").read_text(encoding="utf-8")
    ks, e_dbl, e_sng = [], [], []
    pat = re.compile(
        r"k=\s*([0-9.]+):\s*mirror-law \(mult=2\) \|\|w\|\|_L2 = ([0-9.]+).*?"
        r"single-phase \(mult=1\) \|\|w\|\|_L2 = ([0-9.]+)"
    )
    for m in pat.finditer(txt_beam):
        ks.append(float(m.group(1)))
        e_dbl.append(float(m.group(2)))
        e_sng.append(float(m.group(3)))
    assert len(ks) == 4, f"Expected 4 beam k values, got {ks}"

    bodies = []
    comp_10k1, comp_kb, comp_kaerr, comp_kberr, log_k0 = [], [], [], [], []
    short_labels = {
        "2D Unit Disk (r=1)": "2D Disk",
        "2D Ellipse (1, 0.7)": "2D Ell. (0.7)",
        "2D Ellipse (1, 0.5)": "2D Ell. (0.5)",
        "2D Quartic Oval": "2D Quartic",
        "3D Unit Ball (r=1)": "3D Ball",
        "3D Ellipsoid (1, 0.8, 0.6)": "3D Ellipsoid",
    }
    in_thresh = False
    for ln in txt_cert.splitlines():
        if "Certified 5-Component Thresholds" in ln:
            in_thresh = True
            continue
        if not in_thresh:
            continue
        for full_name, short_name in short_labels.items():
            if full_name in ln:
                tail = ln.split(full_name, 1)[1].split()
                # tail = [d, 10K_1, K_B, K_init+e, K_A,err, K_B,err, '[', lo, hi]
                bodies.append(short_name)
                comp_10k1.append(float(tail[1]))
                comp_kb.append(float(tail[2]))
                comp_kaerr.append(float(tail[4]))
                comp_kberr.append(float(tail[5]))
                log_k0.append(float(tail[3]))
    assert len(bodies) == 6, f"Expected 6 bodies, got {bodies}"

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.15, 3.28), gridspec_kw={"width_ratios": [1.0, 1.18]})

    ks_arr = np.array(ks)
    ax1.loglog(ks_arr, e_sng, "s--", color=CRIMSON, lw=1.6, ms=5.2, label=r"Single-phase ($O(1)$)")
    ax1.loglog(ks_arr, e_dbl, "o-", color=TEAL, lw=1.8, ms=5.5, label=r"Mirror-law ($2\times$ phase)")
    ref_line = e_dbl[0] * (ks_arr / ks_arr[0]) ** (-0.5)
    ax1.loglog(ks_arr, ref_line, ":", color=NAVY, lw=1.35, label=r"Slope $k^{-1/2}$")
    ax1.set_xticks(ks)
    ax1.set_xticklabels([str(int(k)) for k in ks])
    ax1.xaxis.set_minor_formatter(NullFormatter())
    ax1.yaxis.set_minor_formatter(NullFormatter())
    ax1.set_yticks([0.1, 0.2, 0.4, 0.6])
    ax1.set_yticklabels(["0.1", "0.2", "0.4", "0.6"])
    ax1.set_xlim(34, 380)
    ax1.set_ylim(0.08, 0.72)
    ax1.set_xlabel(r"Wavenumber $k$")
    ax1.set_ylabel(r"Boundary residual $\|w_z\|_{L^2(\partial\Omega)}$")
    ax1.set_title(r"(a) Mirror-law decay on $C^3$ graph", pad=6)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.4)
    ax1.grid(True, which="major", alpha=0.35)

    y_pos = np.arange(len(bodies))
    colors = [NAVY if b.startswith("2D") else TEAL for b in bodies]
    bars = ax2.barh(y_pos, log_k0, color=colors, height=0.58, alpha=0.32, edgecolor="#1E293B", lw=0.75,
                    label=r"Full $K_0 = K_{\mathrm{init+exp}}$")
    ax2.scatter(comp_10k1, y_pos, marker="|", s=45, color=SLATE, lw=1.4, zorder=5, label=r"$10K_1$")
    ax2.scatter(comp_kberr, y_pos + 0.11, marker="s", s=16, color=AMBER, zorder=5, label=r"$K_{\mathrm{B,err}}$")
    ax2.scatter(comp_kaerr, y_pos - 0.11, marker="^", s=18, color=TEAL, zorder=5, label=r"$K_{\mathrm{A,err}}$")
    ax2.scatter(comp_kb, y_pos, marker="o", s=18, color=CRIMSON, zorder=5, label=r"$K_B$")

    for bar, val in zip(bars, log_k0):
        ax2.text(val + 2.8, bar.get_y() + bar.get_height() / 2.0, f"{val:.1f}",
                 va="center", ha="left", fontsize=8.0, color="#1E293B", fontweight="bold")
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(bodies, fontsize=8.1)
    ax2.set_ylim(7.35, -0.62)
    ax2.set_xlim(0, 178)
    ax2.set_xlabel(r"Complete upper bound $\log_{10} K_0(\Omega)$")
    ax2.set_title(r"(b) All 5 components and full $K_0(\Omega)$", pad=6)
    ax2.legend(loc="lower center", bbox_to_anchor=(0.50, 0.01), frameon=True, framealpha=0.96, fontsize=6.7, ncol=2,
               columnspacing=0.9, handletextpad=0.35, borderpad=0.35)
    ax2.grid(True, axis="x")

    fig.tight_layout(pad=0.95, w_pad=1.2)
    out = FIG_DIR / "fig4_beams_and_k0_bodies.pdf"
    fig.savefig(out)
    shutil.copy2(out, INTRO_FIG_DIR / out.name)
    plt.close(fig)


if __name__ == "__main__":
    fig1_wedge_two_constants()
    fig2_minorant_and_hankel()
    fig3_scaling_and_beams()
    fig4_beams_and_k0_bodies()
    print("Generated 4 vector PDF figures in figures/ (and 3 companion copies in intro/figures/).")
