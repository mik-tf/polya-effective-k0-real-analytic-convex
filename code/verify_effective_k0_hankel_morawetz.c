/*
 * verify_effective_k0_hankel_morawetz.c
 * Independent ISO C99 double-precision numerical corroboration (evidence only;
 * all analytical proofs are in paper.md) using -lm for Bessel/Hankel functions:
 *   1. Lemma 1 complex-scaled coercivity ratio across x in [x0, 100]
 *   2. Lemma 7: Watson monotonicity d/dt(t |H_nu^(1)(t)|^2) <= 0 for nu >= 1/2
 *      and Rellich-Green exterior DtN boundary inequality Q_nu(t) <= 0
 *      across dimensions d in {2, 3, 4, 5, 6, 8, 10}, modes l = 0..12, t in [1, 100]
 *      (including the sole nu = 0 mode at d = 2, l = 0).
 *   3. Lemma 6 Nicholson/Watson Hankel upper bounds |H_nu^(1)(t)| < 1/sqrt(t) < 2/sqrt(t)
 *      and |(H_nu^(1))'(t)| <= 3/(2*sqrt(t)) < 3/sqrt(t) for t >= max(1, 2*(nu + 1)).
 *
 * Compile twice with:
 *   gcc -std=c99 -Wall -Wextra -Werror -D_XOPEN_SOURCE=700 -O0 -ffp-contract=off -mno-fma verify_effective_k0_hankel_morawetz.c -lm -o verify_O0
 *   gcc -std=c99 -Wall -Wextra -Werror -D_XOPEN_SOURCE=700 -O2 -ffp-contract=off -mno-fma verify_effective_k0_hankel_morawetz.c -lm -o verify_O2
 * and check bitwise identical stdout (diff -u out_O0 out_O2 and sha256sum).
 */

#ifndef _XOPEN_SOURCE
#define _XOPEN_SOURCE 700
#endif
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

static void bessel_int(int n, double t, double *J, double *Y, double *Jp, double *Yp) {
    double ym1 = y0(t);
    double ycurr = y1(t);
    double yn, ynm1;
    if (n == 0) {
        yn = ym1;
        *Yp = -ycurr;
    } else if (n == 1) {
        yn = ycurr;
        *Yp = ym1 - ycurr / t;
    } else {
        for (int k = 1; k < n; ++k) {
            double ynext = (2.0 * k / t) * ycurr - ym1;
            ym1 = ycurr;
            ycurr = ynext;
        }
        yn = ycurr;
        ynm1 = ym1;
        *Yp = ynm1 - ((double)n / t) * yn;
    }
    *Y = yn;

    int M = n + (int)(2.0 * t) + 60;
    if (M < n + 60) M = n + 60;
    double jp1 = 0.0;
    double jcurr = 1.0e-30;
    double jn = 0.0, jnm1 = 0.0, j0_raw = 0.0, j1_raw = 0.0;
    for (int k = M; k >= 1; --k) {
        double jm1 = (2.0 * k / t) * jcurr - jp1;
        if (fabs(jm1) > 1.0e100) {
            double s = 1.0e-100;
            jm1 *= s; jcurr *= s; jp1 *= s;
            jn *= s; jnm1 *= s; j0_raw *= s; j1_raw *= s;
        }
        if (k - 1 == n) jn = jm1;
        if (k - 1 == n - 1) jnm1 = jm1;
        if (k - 1 == 1) j1_raw = jm1;
        if (k - 1 == 0) j0_raw = jm1;
        jp1 = jcurr;
        jcurr = jm1;
    }
    double j0_ref = j0(t), j1_ref = j1(t);
    double scale = (fabs(j0_ref) >= fabs(j1_ref)) ? (j0_ref / j0_raw) : (j1_ref / j1_raw);
    *J = jn * scale;
    if (n == 0) {
        *Jp = -j1_ref;
    } else {
        *Jp = jnm1 * scale - ((double)n / t) * (*J);
    }
}

static void bessel_half_int(int n, double t, double *J, double *Y, double *Jp, double *Yp) {
    double pref = sqrt(2.0 / (M_PI * t));
    double s = sin(t), c = cos(t);
    double y0h = -pref * c;
    double y1h = pref * (-c / t - s);
    double j0h = pref * s;
    double j1h = pref * (s / t - c);
    double nu = n + 0.5;

    double yn, ynm1;
    if (n == 0) {
        yn = y0h;
        *Yp = -y1h + (0.5 / t) * y0h;
    } else if (n == 1) {
        yn = y1h;
        *Yp = y0h - (1.5 / t) * y1h;
    } else {
        double ym1 = y0h, yc = y1h;
        for (int k = 1; k < n; ++k) {
            double nuk = k + 0.5;
            double ynext = (2.0 * nuk / t) * yc - ym1;
            ym1 = yc;
            yc = ynext;
        }
        yn = yc;
        ynm1 = ym1;
        *Yp = ynm1 - (nu / t) * yn;
    }
    *Y = yn;

    int M = n + (int)(2.0 * t) + 60;
    if (M < n + 60) M = n + 60;
    double jp1 = 0.0;
    double jcurr = 1.0e-30;
    double jn = 0.0, jnm1 = 0.0, j0_raw = 0.0, j1_raw = 0.0;
    for (int k = M; k >= 1; --k) {
        double nuk = k + 0.5;
        double jm1 = (2.0 * nuk / t) * jcurr - jp1;
        if (fabs(jm1) > 1.0e100) {
            double sc = 1.0e-100;
            jm1 *= sc; jcurr *= sc; jp1 *= sc;
            jn *= sc; jnm1 *= sc; j0_raw *= sc; j1_raw *= sc;
        }
        if (k - 1 == n) jn = jm1;
        if (k - 1 == n - 1) jnm1 = jm1;
        if (k - 1 == 1) j1_raw = jm1;
        if (k - 1 == 0) j0_raw = jm1;
        jp1 = jcurr;
        jcurr = jm1;
    }
    double scale = (fabs(j0h) >= fabs(j1h)) ? (j0h / j0_raw) : (j1h / j1_raw);
    *J = jn * scale;
    if (n == 0) {
        *Jp = -j1h + (0.5 / t) * j0h;
    } else {
        *Jp = jnm1 * scale - (nu / t) * (*J);
    }
}

static void bessel_eval(int two_nu, double t, double *J, double *Y, double *Jp, double *Yp) {
    if (two_nu % 2 == 0) {
        bessel_int(two_nu / 2, t, J, Y, Jp, Yp);
    } else {
        bessel_half_int((two_nu - 1) / 2, t, J, Y, Jp, Yp);
    }
}

int main(void) {
    /* 1. Lemma 1 coercivity ratio */
    double theta = M_PI / 8.0;
    double st = sin(theta), ct = cos(theta), c2t = cos(2.0 * theta);
    double c1 = 0.5 * st;
    double x0_vals[6] = {1e-4, 1e-3, 1e-2, 0.1, 0.5, 1.0};
    double min_coer_ratio = 1e9;
    for (int i = 0; i < 6; ++i) {
        double x0 = x0_vals[i];
        for (int j = 0; j <= 500; ++j) {
            double x = x0 * pow(100.0 / x0, (double)j / 500.0);
            double num = 2.0 * x * st * (1.0 + x * ct);
            double den = 1.0 + 2.0 * x * ct + x * x * c2t;
            double ratio = (num / den) / (c1 * x0);
            if (den <= 0.0 || ratio < 1.0) {
                fprintf(stderr, "FAIL Lemma 1 coercivity at x0=%g x=%g ratio=%g\n", x0, x, ratio);
                return 1;
            }
            if (ratio < min_coer_ratio) min_coer_ratio = ratio;
        }
    }
    printf("[1/3] Lemma 1 coercivity ratio: min(LHS / (c1*x0)) = %.6f (>= 1.000000) PASS\n", min_coer_ratio);

    /* 2. Lemma 7 across d in {2, 3, 4, 5, 6, 8, 10}, l = 0..12, t in [1, 100] */
    int dims[7] = {2, 3, 4, 5, 6, 8, 10};
    double max_wronsk_err = 0.0;
    double max_Q_val = -1e9;
    double max_watson_deriv_ge_half = -1e9;
    double min_f0_sq_t1 = 1e9;
    int total_checks = 0;

    for (int di = 0; di < 7; ++di) {
        int d = dims[di];
        for (int l = 0; l <= 12; ++l) {
            int two_nu = 2 * l + (d - 2);
            double nu = 0.5 * two_nu;
            for (int ti = 0; ti <= 100; ++ti) {
                double t = 1.0 + 99.0 * ((double)ti / 100.0);
                double J, Y, Jp, Yp;
                bessel_eval(two_nu, t, &J, &Y, &Jp, &Yp);

                double w_err = fabs((J * Yp - Y * Jp) - 2.0 / (M_PI * t)) / (2.0 / (M_PI * t));
                if (w_err > max_wronsk_err) max_wronsk_err = w_err;
                if (w_err > 1e-9) {
                    fprintf(stderr, "FAIL Wronskian d=%d l=%d t=%.2f err=%.3e\n", d, l, t, w_err);
                    return 2;
                }

                double sqt = sqrt(t);
                double f_re = sqt * J, f_im = sqt * Y;
                double fp_re = sqt * Jp + J / (2.0 * sqt);
                double fp_im = sqt * Yp + Y / (2.0 * sqt);
                double f_sq = f_re * f_re + f_im * f_im;
                double fp_sq = fp_re * fp_re + fp_im * fp_im;

                double E_nu = fp_sq + (1.0 - (nu * nu - 0.25) / (t * t)) * f_sq;
                double Q_nu = (E_nu - 4.0 / M_PI) - ((double)(d - 1) / (2.0 * t * t)) * f_sq;
                if (Q_nu > max_Q_val) max_Q_val = Q_nu;
                if (Q_nu > 1e-11) {
                    fprintf(stderr, "FAIL Q_nu > 0 at d=%d l=%d t=%.2f Q_nu=%.6e\n", d, l, t, Q_nu);
                    return 3;
                }

                double watson_d = (J * J + Y * Y) + 2.0 * t * (J * Jp + Y * Yp);
                if (two_nu >= 1) {
                    if (watson_d > max_watson_deriv_ge_half) max_watson_deriv_ge_half = watson_d;
                    if (watson_d > 1e-11) {
                        fprintf(stderr, "FAIL Watson monotonicity nu=%.1f t=%.2f d=%.6e\n", nu, t, watson_d);
                        return 4;
                    }
                } else {
                    if (watson_d <= 0.0) {
                        fprintf(stderr, "FAIL nu=0 increasing at t=%.2f d=%.6e\n", t, watson_d);
                        return 5;
                    }
                    if (f_sq < min_f0_sq_t1) min_f0_sq_t1 = f_sq;
                }
                ++total_checks;
            }
        }
    }
    if (min_f0_sq_t1 <= 1.0 / M_PI) {
        fprintf(stderr, "FAIL |f_0(1)|^2 <= 1/pi\n");
        return 6;
    }
    printf("[2/3] Lemma 7 (%d checks, d in {2,3,4,5,6,8,10}, l=0..12, t=1..100): max_Wronsk_rel=%.3e, "
           "max_Q_nu=%.6e (<= 0), max_Watson_deriv(nu>=1/2)=%.6e (<= 0), min|f_0(t>=1)|^2=%.6f (> 1/pi=%.6f) PASS\n",
           total_checks, max_wronsk_err, max_Q_val, max_watson_deriv_ge_half, min_f0_sq_t1, 1.0 / M_PI);

    /* 3. Lemma 6 Nicholson/Watson Hankel upper bounds for t >= max(1, 2*(nu + 1)) */
    double max_h_ratio = 0.0, max_hp_ratio = 0.0;
    for (int two_nu = 0; two_nu <= 16; ++two_nu) {
        double nu = 0.5 * two_nu;
        double t_min = 2.0 * (nu + 1.0);
        if (t_min < 1.0) t_min = 1.0;
        for (int ti = 0; ti <= 80; ++ti) {
            double t = t_min * (1.0 + 0.25 * ti);
            double J, Y, Jp, Yp;
            bessel_eval(two_nu, t, &J, &Y, &Jp, &Yp);
            double h_abs = hypot(J, Y);
            double hp_abs = hypot(Jp, Yp);
            double r1 = h_abs * sqrt(t);
            double r2 = hp_abs * sqrt(t);
            if (r1 > max_h_ratio) max_h_ratio = r1;
            if (r2 > max_hp_ratio) max_hp_ratio = r2;
            if (r1 > 1.0 || r2 > 1.5) {
                fprintf(stderr, "FAIL Lemma 6 Hankel bound nu=%.1f t=%.2f r1=%.4f r2=%.4f\n", nu, t, r1, r2);
                return 7;
            }
        }
    }
    printf("[3/3] Lemma 6 Hankel bounds (nu=0..8, t>=max(1,2*(nu+1))): max(sqrt(t)|H|)=%.6f (< 1 < 2), "
           "max(sqrt(t)|H'|)=%.6f (< 1.5 < 3) PASS\n", max_h_ratio, max_hp_ratio);
    printf("ALL C99 NUMERICAL CORROBORATION CHECKS PASSED.\n");
    return 0;
}
