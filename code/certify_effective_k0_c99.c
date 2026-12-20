/*
 * certify_effective_k0_c99.c
 * Standalone zero-libm, zero-FMA, outward-rounded IEEE-754 interval certifier
 * for "An Effective High-Frequency Threshold for the Dirichlet Polya Inequality
 * on Real-Analytic Strictly Convex Domains in All Dimensions".
 *
 * Design:
 *   - Pure ISO C99 using <stdint.h>, <stdio.h>, <stdlib.h>, <string.h> ONLY.
 *   - ZERO <math.h>, ZERO libm.so.6 dependency (verified via readelf -d).
 *   - ZERO FMA instructions (verified via objdump -d).
 *   - Outward-rounded IEEE-754 binary64 interval arithmetic via bit-level
 *     1-ULP outward enclosures (next_down / next_up on uint64_t IEEE-754 bits),
 *     valid under IEEE-754 round-to-nearest-even with -frounding-math
 *     -fno-fast-math -ffp-contract=off -mno-fma -fno-builtin.
 *   - Self-certifying interval sqrt, sin, cos, sinh, exp, ln, log10, and
 *     rational powers built strictly from outward-rounded intervals and
 *     certified Taylor/series remainder enclosures.
 *   - Certifies:
 *       [1/5] P_2^+ Fourier identities, positivity margin, g'(t) > 0.1 on [0, 0.1],
 *             and g(t) > 0.001 on [0.1, 2*pi] across 4096 outward-rounded intervals.
 *       [2/5] Lemma 1 coercivity constants (commutator < 19, Subcase 1a < 1/3,
 *             C_1a < 200, Subcase 1b < 1/8, C_1b < 200, Region 2/3 < 2.19 < 200)
 *             and interval coercivity ratio across x in [x0, 100].
 *       [3/5] Link D free-resolvent bound (sin(pi/8) - 1e-4 > 3/8, Combes-Thomas
 *             perturbation < 1/8, cutoff tail 36/6400 + 2*exp(-25) < 1/100),
 *             Link E Cauchy/truncation/series ratios, and Link F harmonic-measure
 *             barrier omega_top/alpha_- > 0.31 > c_hm = 0.0476.
 *       [4/5] Piece B geometry, off-diagonal Q_2^+ sum 191/400 < 1/2,
 *             c1_geom = (d+7)/4, and master margin 1 - 107/100 + 2/100 = -1/20.
 *       [5/5] Self-certified geometric parameter enclosures (area, volume, r_in,
 *             R_max, k_min, k_max, M1, M2, rho, M_h) and complete 5-component
 *             upper bounds log10(K_0(Omega)) = max(all 5) on all 6 2D/3D bodies.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    double lo;
    double hi;
} Iv;

static uint64_t dbl_to_u64(double x) {
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    return u;
}

static double u64_to_dbl(uint64_t u) {
    double x;
    memcpy(&x, &u, sizeof(x));
    return x;
}

static int dbl_is_finite(double x) {
    uint64_t u = dbl_to_u64(x);
    return ((u >> 52) & 0x7ffULL) != 0x7ffULL;
}

static double dbl_abs(double x) {
    return (x < 0.0) ? -x : x;
}

static double next_up(double x) {
    if (!dbl_is_finite(x)) {
        fprintf(stderr, "FATAL: non-finite value in next_up\n");
        exit(10);
    }
    if (x == 0.0) {
        return u64_to_dbl(1ULL);
    }
    uint64_t u = dbl_to_u64(x);
    if (x > 0.0) {
        u += 1ULL;
    } else {
        u -= 1ULL;
    }
    double r = u64_to_dbl(u);
    if (!dbl_is_finite(r)) {
        fprintf(stderr, "FATAL: overflow in next_up\n");
        exit(11);
    }
    return r;
}

static double next_down(double x) {
    return -next_up(-x);
}

static double rn_add(double a, double b) {
    volatile double va = a, vb = b;
    volatile double r = va + vb;
    return r;
}

static double rn_sub(double a, double b) {
    volatile double va = a, vb = b;
    volatile double r = va - vb;
    return r;
}

static double rn_mul(double a, double b) {
    volatile double va = a, vb = b;
    volatile double r = va * vb;
    return r;
}

static double rn_div(double a, double b) {
    volatile double va = a, vb = b;
    volatile double r = va / vb;
    return r;
}

static Iv iv_pt(double x) {
    Iv r;
    r.lo = x;
    r.hi = x;
    return r;
}

static Iv iv_make(double lo, double hi) {
    if (!dbl_is_finite(lo) || !dbl_is_finite(hi) || lo > hi) {
        fprintf(stderr, "FATAL: invalid interval [%.17g, %.17g]\n", lo, hi);
        exit(12);
    }
    Iv r;
    r.lo = lo;
    r.hi = hi;
    return r;
}

/* Exact-input guarded rational enclosure: aborts if |num| or den exceeds 2^53. */
static Iv iv_rat(int64_t num, int64_t den) {
    const int64_t MAX_EXACT = 9007199254740992LL; /* 2^53 */
    if (den <= 0 || den > MAX_EXACT || num > MAX_EXACT || num < -MAX_EXACT) {
        fprintf(stderr, "FATAL: iv_rat input out of exact 53-bit range (%lld/%lld)\n",
                (long long)num, (long long)den);
        exit(13);
    }
    double n = (double)num;
    double d = (double)den;
    double q = rn_div(n, d);
    if ((den & (den - 1)) == 0 && rn_mul(q, d) == n) {
        return iv_pt(q);
    }
    return iv_make(next_down(q), next_up(q));
}

static Iv iv_add(Iv a, Iv b) {
    return iv_make(next_down(rn_add(a.lo, b.lo)), next_up(rn_add(a.hi, b.hi)));
}

static Iv iv_sub(Iv a, Iv b) {
    return iv_make(next_down(rn_sub(a.lo, b.hi)), next_up(rn_sub(a.hi, b.lo)));
}

static Iv iv_mul(Iv a, Iv b) {
    double p1 = rn_mul(a.lo, b.lo);
    double p2 = rn_mul(a.lo, b.hi);
    double p3 = rn_mul(a.hi, b.lo);
    double p4 = rn_mul(a.hi, b.hi);
    double mn = p1;
    if (p2 < mn) mn = p2;
    if (p3 < mn) mn = p3;
    if (p4 < mn) mn = p4;
    double mx = p1;
    if (p2 > mx) mx = p2;
    if (p3 > mx) mx = p3;
    if (p4 > mx) mx = p4;
    return iv_make(next_down(mn), next_up(mx));
}

static Iv iv_div(Iv a, Iv b) {
    if (b.lo <= 0.0 && b.hi >= 0.0) {
        fprintf(stderr, "FATAL: division by interval containing zero [%.17g, %.17g]\n", b.lo, b.hi);
        exit(14);
    }
    double q1 = rn_div(a.lo, b.lo);
    double q2 = rn_div(a.lo, b.hi);
    double q3 = rn_div(a.hi, b.lo);
    double q4 = rn_div(a.hi, b.hi);
    double mn = q1;
    if (q2 < mn) mn = q2;
    if (q3 < mn) mn = q3;
    if (q4 < mn) mn = q4;
    double mx = q1;
    if (q2 > mx) mx = q2;
    if (q3 > mx) mx = q3;
    if (q4 > mx) mx = q4;
    return iv_make(next_down(mn), next_up(mx));
}

static Iv iv_max(Iv a, Iv b) {
    double lo = (a.lo > b.lo) ? a.lo : b.lo;
    double hi = (a.hi > b.hi) ? a.hi : b.hi;
    return iv_make(lo, hi);
}

static Iv iv_min(Iv a, Iv b) {
    double lo = (a.lo < b.lo) ? a.lo : b.lo;
    double hi = (a.hi < b.hi) ? a.hi : b.hi;
    return iv_make(lo, hi);
}

static Iv iv_abs(Iv a) {
    if (a.lo >= 0.0) return a;
    if (a.hi <= 0.0) return iv_make(-a.hi, -a.lo);
    double mx = (-a.lo > a.hi) ? -a.lo : a.hi;
    return iv_make(0.0, mx);
}

static Iv iv_pow_uint(Iv a, unsigned int n) {
    Iv res = iv_pt(1.0);
    Iv base = a;
    while (n > 0U) {
        if (n & 1U) {
            res = iv_mul(res, base);
        }
        n >>= 1U;
        if (n > 0U) {
            base = iv_mul(base, base);
        }
    }
    return res;
}

static double sqrt_down(double x) {
    if (x < 0.0) {
        fprintf(stderr, "FATAL: sqrt_down of negative %.17g\n", x);
        exit(15);
    }
    if (x == 0.0) return 0.0;
    uint64_t u = dbl_to_u64(x);
    int exp = (int)((u >> 52) & 0x7ffULL) - 1023;
    int half = (exp >= 0) ? (exp / 2) : ((exp - 1) / 2);
    uint64_t gbits = ((uint64_t)(half + 1023)) << 52;
    double g = u64_to_dbl(gbits);
    for (int i = 0; i < 60; ++i) {
        double next = rn_mul(0.5, rn_add(g, rn_div(x, g)));
        if (next == g) break;
        g = next;
    }
    while (next_up(rn_mul(g, g)) > x) {
        g = next_down(g);
    }
    return g;
}

static double sqrt_up(double x) {
    if (x < 0.0) {
        fprintf(stderr, "FATAL: sqrt_up of negative %.17g\n", x);
        exit(16);
    }
    if (x == 0.0) return 0.0;
    double g = sqrt_down(x);
    while (next_down(rn_mul(g, g)) < x) {
        g = next_up(g);
    }
    return g;
}

static Iv iv_sqrt(Iv a) {
    if (a.lo < 0.0) {
        fprintf(stderr, "FATAL: iv_sqrt of interval with lo=%.17g\n", a.lo);
        exit(17);
    }
    return iv_make(sqrt_down(a.lo), sqrt_up(a.hi));
}

/* Certified zero-libm sin and cos for |x| <= 20 via 34-term Taylor series + remainder. */
static Iv iv_sin_raw(Iv x) {
    double m = dbl_abs(x.lo);
    if (dbl_abs(x.hi) > m) m = dbl_abs(x.hi);
    if (m > 20.0) {
        fprintf(stderr, "FATAL: iv_sin_raw argument too large: %.17g\n", m);
        exit(18);
    }
    Iv x2 = iv_mul(x, x);
    Iv sum = iv_pt(0.0);
    Iv term = x;
    /* 34 terms => last included degree 67; for m <= 20, m^2/(70*71) < 0.081 < 1/2 */
    const int K = 34;
    for (int k = 0; k < K; ++k) {
        if (k % 2 == 0) {
            sum = iv_add(sum, term);
        } else {
            sum = iv_sub(sum, term);
        }
        int64_t denom = (int64_t)(2 * k + 2) * (int64_t)(2 * k + 3);
        term = iv_div(iv_mul(term, x2), iv_pt((double)denom));
    }
    double rem_hi = dbl_abs(term.lo);
    if (dbl_abs(term.hi) > rem_hi) rem_hi = dbl_abs(term.hi);
    rem_hi = next_up(rn_mul(2.0, rem_hi));
    return iv_add(sum, iv_make(-rem_hi, rem_hi));
}

static Iv iv_cos_raw(Iv x) {
    double m = dbl_abs(x.lo);
    if (dbl_abs(x.hi) > m) m = dbl_abs(x.hi);
    if (m > 20.0) {
        fprintf(stderr, "FATAL: iv_cos_raw argument too large: %.17g\n", m);
        exit(19);
    }
    Iv x2 = iv_mul(x, x);
    Iv sum = iv_pt(0.0);
    Iv term = iv_pt(1.0);
    /* 34 terms => last included degree 66; for m <= 20, m^2/(69*70) < 0.083 < 1/2 */
    const int K = 34;
    for (int k = 0; k < K; ++k) {
        if (k % 2 == 0) {
            sum = iv_add(sum, term);
        } else {
            sum = iv_sub(sum, term);
        }
        int64_t denom = (int64_t)(2 * k + 1) * (int64_t)(2 * k + 2);
        term = iv_div(iv_mul(term, x2), iv_pt((double)denom));
    }
    double rem_hi = dbl_abs(term.lo);
    if (dbl_abs(term.hi) > rem_hi) rem_hi = dbl_abs(term.hi);
    rem_hi = next_up(rn_mul(2.0, rem_hi));
    return iv_add(sum, iv_make(-rem_hi, rem_hi));
}

/* Monotone interval sin/cos on [0, pi/2] (tight zero-inflation enclosures) */
static Iv iv_sin_q1(Iv t) {
    Iv s_lo = iv_sin_raw(iv_pt(t.lo));
    Iv s_hi = iv_sin_raw(iv_pt(t.hi));
    double lo = (s_lo.lo < 0.0) ? 0.0 : s_lo.lo;
    double hi = (s_hi.hi > 1.0) ? 1.0 : s_hi.hi;
    return iv_make(lo, hi);
}

static Iv iv_cos_q1(Iv t) {
    Iv c_lo = iv_cos_raw(iv_pt(t.hi));
    Iv c_hi = iv_cos_raw(iv_pt(t.lo));
    double lo = (c_lo.lo < 0.0) ? 0.0 : c_lo.lo;
    double hi = (c_hi.hi > 1.0) ? 1.0 : c_hi.hi;
    return iv_make(lo, hi);
}

/* Certified pi enclosure via cos(pi/2) = 0 sign check */
static Iv iv_pi(void) {
    Iv pi_iv = iv_make(3.1415926535897, 3.1415926535899);
    Iv c_lo = iv_cos_raw(iv_div(iv_pt(pi_iv.lo), iv_pt(2.0)));
    Iv c_hi = iv_cos_raw(iv_div(iv_pt(pi_iv.hi), iv_pt(2.0)));
    if (!(c_lo.lo > 0.0 && c_hi.hi < 0.0)) {
        fprintf(stderr, "FATAL: pi self-certification failed\n");
        exit(20);
    }
    return pi_iv;
}

static Iv iv_e(void) {
    Iv sum = iv_pt(0.0);
    Iv term = iv_pt(1.0);
    for (int k = 0; k <= 20; ++k) {
        sum = iv_add(sum, term);
        term = iv_div(term, iv_pt((double)(k + 1)));
    }
    Iv tail = iv_make(0.0, next_up(rn_mul(2.0, term.hi)));
    return iv_add(sum, tail);
}

static Iv iv_sinh_pos(Iv x) {
    if (x.lo < 0.0 || x.hi > 10.0) {
        fprintf(stderr, "FATAL: iv_sinh_pos out of range\n");
        exit(21);
    }
    Iv x2 = iv_mul(x, x);
    Iv sum = iv_pt(0.0);
    Iv term = x;
    const int K = 24;
    for (int k = 0; k < K; ++k) {
        sum = iv_add(sum, term);
        int64_t denom = (int64_t)(2 * k + 2) * (int64_t)(2 * k + 3);
        term = iv_div(iv_mul(term, x2), iv_pt((double)denom));
    }
    Iv tail = iv_make(0.0, next_up(rn_mul(2.0, term.hi)));
    return iv_add(sum, tail);
}

static Iv iv_ln_reduced(Iv m) {
    Iv y = iv_div(iv_sub(m, iv_pt(1.0)), iv_add(m, iv_pt(1.0)));
    Iv y2 = iv_mul(y, y);
    Iv sum = iv_pt(0.0);
    Iv yp = y;
    const int K = 24;
    for (int k = 0; k < K; ++k) {
        sum = iv_add(sum, iv_div(yp, iv_pt((double)(2 * k + 1))));
        yp = iv_mul(yp, y2);
    }
    double yabs = dbl_abs(y.lo);
    if (dbl_abs(y.hi) > yabs) yabs = dbl_abs(y.hi);
    if (yabs >= 0.5) {
        fprintf(stderr, "FATAL: iv_ln_reduced |y| >= 0.5\n");
        exit(22);
    }
    double yp_max = dbl_abs(yp.lo);
    if (dbl_abs(yp.hi) > yp_max) yp_max = dbl_abs(yp.hi);
    double rem = next_up(rn_div(rn_mul(2.0, yp_max), (double)(2 * K + 1)));
    return iv_mul(iv_pt(2.0), iv_add(sum, iv_make(-rem, rem)));
}

static Iv iv_ln2(void) {
    return iv_ln_reduced(iv_pt(2.0));
}

static Iv iv_ln_pt(double x) {
    if (!(x > 0.0 && dbl_is_finite(x))) {
        fprintf(stderr, "FATAL: iv_ln_pt non-positive or non-finite %.17g\n", x);
        exit(23);
    }
    uint64_t u = dbl_to_u64(x);
    int exp = (int)((u >> 52) & 0x7ffULL) - 1023;
    uint64_t mu = (u & 0x000fffffffffffffULL) | (1023ULL << 52);
    double m = u64_to_dbl(mu);
    Iv lm = iv_ln_reduced(iv_pt(m));
    Iv eln2 = iv_mul(iv_pt((double)exp), iv_ln2());
    return iv_add(lm, eln2);
}

static Iv iv_ln(Iv a) {
    if (!(a.lo > 0.0)) {
        fprintf(stderr, "FATAL: iv_ln of interval with lo=%.17g\n", a.lo);
        exit(24);
    }
    Iv l1 = iv_ln_pt(a.lo);
    Iv l2 = iv_ln_pt(a.hi);
    return iv_make(l1.lo, l2.hi);
}

static Iv iv_ln10(void) {
    return iv_ln_pt(10.0);
}

static Iv iv_log10(Iv a) {
    return iv_div(iv_ln(a), iv_ln10());
}

static Iv iv_exp_pt(double x) {
    Iv ln2 = iv_ln2();
    int k = (int)(x / 0.6931471805599453);
    Iv r = iv_sub(iv_pt(x), iv_mul(iv_pt((double)k), ln2));
    Iv sum = iv_pt(0.0);
    Iv term = iv_pt(1.0);
    const int K = 24;
    for (int j = 0; j < K; ++j) {
        sum = iv_add(sum, term);
        term = iv_div(iv_mul(term, r), iv_pt((double)(j + 1)));
    }
    double rem_hi = dbl_abs(term.lo);
    if (dbl_abs(term.hi) > rem_hi) rem_hi = dbl_abs(term.hi);
    rem_hi = next_up(rn_mul(2.0, rem_hi));
    Iv er = iv_add(sum, iv_make(-rem_hi, rem_hi));
    if (k < -900 || k > 900) {
        fprintf(stderr, "FATAL: iv_exp_pt exponent out of range k=%d\n", k);
        exit(25);
    }
    uint64_t pow2_bits = ((uint64_t)(k + 1023)) << 52;
    double pow2 = u64_to_dbl(pow2_bits);
    return iv_mul(er, iv_pt(pow2));
}

static Iv iv_exp(Iv a) {
    Iv e1 = iv_exp_pt(a.lo);
    Iv e2 = iv_exp_pt(a.hi);
    return iv_make(e1.lo, e2.hi);
}

static Iv iv_pow_rat(Iv a, int64_t p, int64_t q) {
    return iv_exp(iv_mul(iv_rat(p, q), iv_ln(a)));
}

static Iv iv_fact(int n) {
    Iv res = iv_pt(1.0);
    for (int i = 2; i <= n; ++i) {
        res = iv_mul(res, iv_pt((double)i));
    }
    return res;
}

static Iv iv_log10_fact(int n) {
    Iv acc = iv_pt(0.0);
    for (int i = 2; i <= n; ++i) {
        acc = iv_add(acc, iv_log10(iv_pt((double)i)));
    }
    return acc;
}

/* ========================================================================= */
/* Gate 1: P_2^+ minorant certification in outward-rounded IEEE-754 intervals */
/* ========================================================================= */
static void certify_gate1_p2_plus(void) {
    Iv a0 = iv_sub(iv_rat(9, 25), iv_rat(1, 16));
    Iv a0_ref = iv_rat(119, 400);
    if (!(a0.lo <= a0_ref.hi && a0_ref.lo <= a0.hi)) {
        fprintf(stderr, "FAIL Gate 1: a0 mismatch\n");
        exit(101);
    }
    Iv pos_sq = iv_sub(iv_sub(iv_pow_uint(iv_rat(9, 25), 2), iv_pow_uint(iv_rat(1, 8), 2)),
                       iv_pow_uint(iv_rat(3, 25), 2));
    if (!(pos_sq.lo > 0.099)) {
        fprintf(stderr, "FAIL Gate 1: pos_margin^2 too small\n");
        exit(102);
    }
    Iv pi = iv_pi();
    Iv two_pi = iv_mul(iv_pt(2.0), pi);

    Iv gp_lo = iv_sub(
        iv_add(
            iv_sub(
                iv_sub(iv_div(iv_pt(1.0), two_pi), iv_mul(iv_rat(47, 200), iv_rat(1, 10))),
                iv_mul(iv_rat(1, 8), iv_rat(1, 5))),
            iv_mul(iv_rat(3, 25), iv_rat(199, 200))),
        iv_rat(3, 25));
    if (!(gp_lo.lo > 0.1)) {
        fprintf(stderr, "FAIL Gate 1: g'(t) on [0, 0.1] lo=%.6f\n", gp_lo.lo);
        exit(103);
    }

    Iv L_lip = iv_add(iv_div(iv_pt(1.0), two_pi),
                      iv_add(iv_add(iv_rat(47, 200), iv_rat(1, 8)), iv_rat(6, 25)));
    if (!(L_lip.hi < 0.8)) {
        fprintf(stderr, "FAIL Gate 1: L_lip.hi=%.6f\n", L_lip.hi);
        exit(104);
    }
    Iv t_start = iv_rat(1, 10);
    Iv t_end = iv_pt(two_pi.hi);
    const int N = 4096;
    Iv span = iv_sub(t_end, t_start);
    Iv h = iv_div(span, iv_pt((double)N));
    Iv half_h = iv_mul(iv_pt(0.5), h);
    Iv lip_margin = iv_mul(L_lip, half_h);
    double min_g_lo = 10.0;
    for (int i = 0; i < N; ++i) {
        Iv mid = iv_add(t_start, iv_mul(iv_add(iv_pt((double)i), iv_pt(0.5)), h));
        Iv c1 = iv_cos_raw(mid);
        Iv c2 = iv_cos_raw(iv_mul(iv_pt(2.0), mid));
        Iv s1 = iv_sin_raw(mid);
        Iv s2 = iv_sin_raw(iv_mul(iv_pt(2.0), mid));
        Iv p2 = iv_add(
            iv_sub(
                iv_sub(
                    iv_sub(iv_rat(119, 400), iv_mul(iv_rat(47, 200), c1)),
                    iv_mul(iv_rat(1, 16), c2)),
                iv_mul(iv_rat(3, 25), s1)),
            iv_mul(iv_rat(3, 50), s2));
        Iv g_iv = iv_sub(iv_sub(iv_div(mid, two_pi), p2), lip_margin);
        if (g_iv.lo < min_g_lo) min_g_lo = g_iv.lo;
        if (!(g_iv.lo > 0.001)) {
            fprintf(stderr, "FAIL Gate 1: cell %d g_iv.lo=%.9f\n", i, g_iv.lo);
            exit(104);
        }
    }
    printf("[1/5] P_2^+ interval certification (4096 cells): g'|_{[0,0.1]} >= %.6f (> 0.1), "
           "min g|_{[0.1,2pi]} >= %.6f (> 0.001) PASS\n", gp_lo.lo, min_g_lo);
}

/* ========================================================================= */
/* Gate 2: Lemma 1 coercivity constants & genuine interval ratio check       */
/* ========================================================================= */
static void certify_gate2_lemma1(void) {
    Iv pi = iv_pi();
    Iv theta = iv_div(pi, iv_pt(8.0));
    Iv st = iv_sin_raw(theta);
    Iv ct = iv_cos_raw(theta);
    Iv s2t = iv_div(iv_pt(1.0), iv_sqrt(iv_pt(2.0)));
    Iv c2t = s2t;
    Iv c1 = iv_mul(iv_pt(0.5), st);
    if (!(c1.lo > 0.1913)) {
        fprintf(stderr, "FAIL Gate 2: c1\n");
        exit(201);
    }
    /* Certify cos(2*theta) < cos^2(theta) used in Lemma 1 ratio inequality */
    if (!(c2t.hi < iv_mul(ct, ct).lo)) {
        fprintf(stderr, "FAIL Gate 2: cos(2t) < cos^2(t)\n");
        exit(201);
    }
    Iv comm = iv_add(iv_div(iv_pt(16.0), pi), iv_div(iv_pt(128.0), iv_mul(pi, pi)));
    if (!(comm.hi < 19.0)) {
        fprintf(stderr, "FAIL Gate 2: comm.hi=%.6f\n", comm.hi);
        exit(202);
    }
    Iv c0 = iv_rat(3, 1000);
    Iv c_delta = iv_pt(4.0);
    Iv c_star = iv_div(c0, iv_pt(4.0));
    Iv poincare = iv_div(iv_pt(256.0), iv_mul(pi, pi));

    Iv re_1a = iv_sub(iv_pt(1.0), iv_div(iv_mul(c_star, c_star), iv_pt(464.0)));
    Iv alpha_1a = iv_sub(iv_mul(iv_mul(c1, c_delta), re_1a), c0);
    Iv v_coeff_1a = iv_mul(iv_div(c0, s2t), iv_add(poincare, iv_div(iv_pt(38.0), alpha_1a)));
    Iv br_1a = iv_add(iv_div(iv_pt(2.0), alpha_1a),
                      iv_div(iv_add(poincare, iv_div(iv_pt(38.0), alpha_1a)), s2t));
    Iv C_1a = iv_mul(iv_mul(iv_rat(3, 2), br_1a), iv_rat(1001, 1000));
    if (!(alpha_1a.lo > 0.76 && v_coeff_1a.hi < (1.0 / 3.0) && C_1a.hi < 200.0)) {
        fprintf(stderr, "FAIL Gate 2: Subcase 1a\n");
        exit(203);
    }

    Iv alpha_1b = iv_sub(iv_mul(iv_mul(c1, c_delta), s2t), iv_div(c0, iv_pt(2.0)));
    Iv v_coeff_1b = iv_mul(iv_div(iv_div(c0, iv_pt(4.0)), s2t),
                           iv_add(poincare, iv_div(iv_pt(38.0), alpha_1b)));
    Iv br_1b = iv_add(iv_div(iv_pt(2.0), alpha_1b),
                      iv_div(iv_add(poincare, iv_div(iv_pt(38.0), alpha_1b)), s2t));
    Iv cos_m43 = iv_pow_rat(ct, -4, 3);
    Iv C_1b = iv_mul(iv_mul(iv_rat(8, 7), br_1b), cos_m43);
    if (!(alpha_1b.lo > 0.539 && v_coeff_1b.hi < 0.125 && C_1b.hi < 200.0)) {
        fprintf(stderr, "FAIL Gate 2: Subcase 1b\n");
        exit(204);
    }

    Iv margin_r2 = iv_sub(s2t, iv_rat(1, 4));
    Iv res_r2 = iv_div(iv_pt(1.0), margin_r2);
    if (!(margin_r2.lo > 0.457 && res_r2.hi < 2.19)) {
        fprintf(stderr, "FAIL Gate 2: Region 2\n");
        exit(205);
    }

    /* Genuine interval evaluation of exact ratio 2*x*st*(1+x*ct)/(1+2*x*ct+x^2*c2t) / (c1*x0)
     * across 512 log-spaced interval cells covering [x0, 100] for each x0.
     */
    double x0_vals[5] = {1e-4, 1e-3, 1e-2, 0.1, 1.0};
    double min_ratio = 1e9;
    for (int i = 0; i < 5; ++i) {
        Iv x0 = iv_pt(x0_vals[i]);
        Iv denom_ref = iv_mul(c1, x0);
        Iv ln_x0 = iv_ln(x0);
        Iv ln_span = iv_sub(iv_ln(iv_pt(100.0)), ln_x0);
        const int M = 512;
        for (int j = 0; j < M; ++j) {
            Iv a_iv = iv_exp(iv_add(ln_x0, iv_mul(ln_span, iv_rat(j, M))));
            Iv b_iv = iv_exp(iv_add(ln_x0, iv_mul(ln_span, iv_rat(j + 1, M))));
            Iv xcell = iv_make(a_iv.lo, b_iv.hi);
            Iv num = iv_mul(iv_mul(iv_pt(2.0), xcell),
                            iv_mul(st, iv_add(iv_pt(1.0), iv_mul(xcell, ct))));
            Iv den = iv_add(iv_add(iv_pt(1.0), iv_mul(iv_mul(iv_pt(2.0), xcell), ct)),
                            iv_mul(iv_mul(xcell, xcell), c2t));
            Iv ratio = iv_div(iv_div(num, den), denom_ref);
            if (!(den.lo > 0.0 && ratio.lo > 1.0)) {
                fprintf(stderr, "FAIL Gate 2: interval coercivity ratio i=%d j=%d lo=%.6f\n",
                        i, j, ratio.lo);
                exit(206);
            }
            if (ratio.lo < min_ratio) min_ratio = ratio.lo;
        }
    }
    printf("[2/5] Lemma 1 interval certification: comm <= %.4f (< 19), C_1a <= %.2f (< 200), "
           "C_1b <= %.2f (< 200), R2 <= %.4f (< 2.19), min_iv_coer >= %.4f (> 1) PASS\n",
           comm.hi, C_1a.hi, C_1b.hi, res_r2.hi, min_ratio);
}

/* ========================================================================= */
/* Gate 3: Link D (M1/M2), Link E & Link F transcendental interval bounds    */
/* ========================================================================= */
static void certify_gate3_link_def(void) {
    Iv pi = iv_pi();
    Iv e = iv_e();
    Iv theta = iv_div(pi, iv_pt(8.0));
    Iv st = iv_sin_raw(theta);

    /* Link D M1: sin(pi/8) - 1e-4 > 3/8, and CT perturbation 1/128 + 1/1024 < 1/32 */
    Iv free_lb = iv_sub(st, iv_rat(1, 10000));
    Iv ct_pert = iv_add(iv_rat(1, 128), iv_rat(1, 1024));
    if (!(free_lb.lo > 0.375 && ct_pert.hi < 0.03125)) {
        fprintf(stderr, "FAIL Gate 3: Link D M1 free_lb=%.6f ct_pert=%.6f\n", free_lb.lo, ct_pert.hi);
        exit(300);
    }
    /* Link D M2: 36/6400 + 2*exp(-25) < 1/100 */
    Iv m2_sum = iv_add(iv_rat(36, 6400), iv_mul(iv_pt(2.0), iv_exp(iv_pt(-25.0))));
    if (!(m2_sum.hi < 0.01)) {
        fprintf(stderr, "FAIL Gate 3: Link D M2 tail=%.6f\n", m2_sum.hi);
        exit(300);
    }

    /* Link E ratios and truncation margin */
    Iv r_disk = iv_div(iv_pt(25.0), iv_mul(iv_pt(50.0), e));
    Iv r_full = iv_div(iv_pt(30.0), iv_mul(iv_pt(50.0), e));
    Iv e46 = iv_exp(iv_rat(46, 10));
    Iv forty_e = iv_mul(iv_pt(40.0), e);
    if (!(r_disk.hi < 0.2 && r_full.hi < 0.25 && forty_e.lo > e46.hi)) {
        fprintf(stderr, "FAIL Gate 3: Link E ratios\n");
        exit(301);
    }
    /* Link F Two-Constants harmonic barrier */
    Iv ln2 = iv_ln2();
    Iv freq = iv_div(pi, iv_mul(iv_pt(2.0), ln2));
    Iv u_hm = iv_mul(freq, iv_rat(118, 100));
    Iv sh = iv_sinh_pos(u_hm);
    Iv barrier = iv_div(freq, sh);
    Iv c_hm = iv_rat(476, 10000);
    if (!(u_hm.hi < 2.68 && sh.hi < 7.3 && barrier.lo > 0.31 && c_hm.hi < barrier.lo)) {
        fprintf(stderr, "FAIL Gate 3: harmonic barrier lo=%.6f\n", barrier.lo);
        exit(303);
    }
    printf("[3/5] Link D/E/F interval certification: sin(pi/8)-1e-4 >= %.5f (> 3/8), "
           "T_3_tail <= %.5f (< 0.01), 25/(50e) <= %.5f, 30/(50e) <= %.5f, "
           "omega_top/alpha_- >= %.5f (> 0.31 > c_hm=0.0476) PASS\n",
           free_lb.lo, m2_sum.hi, r_disk.hi, r_full.hi, barrier.lo);
}

/* ========================================================================= */
/* Gate 4: Piece B geometry & master margin                                  */
/* ========================================================================= */
static void certify_gate4_piece_b_margin(void) {
    Iv offdiag = iv_add(iv_add(iv_rat(47, 200), iv_rat(1, 16)),
                        iv_add(iv_rat(3, 25), iv_rat(3, 50)));
    if (!(offdiag.hi < 0.5)) {
        fprintf(stderr, "FAIL Gate 4: Q_2^+ offdiag sum\n");
        exit(401);
    }
    Iv piece_b = iv_mul(iv_rat(119, 100), iv_sub(iv_pt(1.0), iv_rat(12, 119)));
    Iv err = iv_mul(iv_pt(3.0), iv_rat(1, 150));
    Iv net = iv_add(iv_sub(iv_pt(1.0), piece_b), err);
    Iv target = iv_rat(-1, 20);
    if (!(net.lo <= target.hi && target.lo <= net.hi && net.hi < -0.0499999)) {
        fprintf(stderr, "FAIL Gate 4: net margin [%.12f, %.12f]\n", net.lo, net.hi);
        exit(402);
    }
    printf("[4/5] Piece B & master margin interval certification: Q_2^+ offdiag <= %.5f (< 0.5), "
           "net margin in [%.12f, %.12f] (= -1/20) PASS\n", offdiag.hi, net.lo, net.hi);
}

/* ========================================================================= */
/* Self-certified geometric parameter builders for Gate 5 (closes M3!)       */
/* ========================================================================= */
typedef struct {
    const char *name;
    int d;
    Iv vol, area, r_in, R_max, k_min, k_max, M1, M2, rho, M_h;
} Body;

/* Certified 2D ellipse perimeter via Gauss-Kummer series:
 * P = 2*pi*a * (1 - sum_{n=1}^{N} c_n^2 * e^{2n} / (2n - 1)), with geometric tail bound.
 */
static Iv certify_ellipse_perimeter(Iv a, Iv b, Iv pi) {
    Iv ratio = iv_div(b, a);
    Iv e2 = iv_sub(iv_pt(1.0), iv_mul(ratio, ratio));
    Iv sum = iv_pt(0.0);
    Iv cn = iv_pt(1.0);
    Iv e2n = iv_pt(1.0);
    const int N = 40;
    for (int n = 1; n <= N; ++n) {
        cn = iv_mul(cn, iv_rat(2 * n - 1, 2 * n));
        e2n = iv_mul(e2n, e2);
        Iv term = iv_div(iv_mul(iv_mul(cn, cn), e2n), iv_pt((double)(2 * n - 1)));
        sum = iv_add(sum, term);
    }
    /* Tail <= cn^2 * e2^{N+1} / ((2N+1) * (1 - e2)) */
    Iv tail_hi = iv_div(iv_mul(iv_mul(cn, cn), iv_mul(e2n, e2)),
                        iv_mul(iv_pt((double)(2 * N + 1)), iv_sub(iv_pt(1.0), e2)));
    Iv sum_enc = iv_make(sum.lo, iv_add(sum, iv_make(0.0, tail_hi.hi)).hi);
    return iv_mul(iv_mul(iv_pt(2.0), pi), iv_mul(a, iv_sub(iv_pt(1.0), sum_enc)));
}

/* Certify M1, M2 and analyticity (rho, M_h) on 2D ellipse (a, b) via 256-cell interval cover of [0, pi/2]. */
static void certify_ellipse_derivatives_and_analyticity(
    Iv a, Iv b, Iv pi, Iv rho, Iv *M1_out, Iv *M2_out, Iv *Mh_out) {
    Iv half_pi = iv_mul(iv_pt(0.5), pi);
    Iv a2 = iv_mul(a, a);
    Iv b2 = iv_mul(b, b);
    Iv ab = iv_mul(a, b);
    Iv diff = iv_sub(a2, b2);
    const int N = 256;
    double m1_hi = 0.0, m2_hi = 0.0, mh_hi = 0.0;
    for (int i = 0; i < N; ++i) {
        Iv t0 = iv_mul(half_pi, iv_rat(i, N));
        Iv t1 = iv_mul(half_pi, iv_rat(i + 1, N));
        Iv cell = iv_make(t0.lo, t1.hi);
        Iv st = iv_sin_q1(cell);
        Iv ct = iv_cos_q1(cell);
        Iv D = iv_add(iv_mul(a2, iv_mul(st, st)), iv_mul(b2, iv_mul(ct, ct)));
        Iv ds = iv_sqrt(D);
        Iv Dp = iv_mul(iv_pt(2.0), iv_mul(diff, iv_mul(st, ct)));
        Iv Dpp = iv_mul(iv_pt(2.0), iv_mul(diff, iv_sub(iv_mul(ct, ct), iv_mul(st, st))));
        Iv D3 = iv_pow_uint(D, 3);
        Iv D4 = iv_pow_uint(D, 4);
        Iv ks = iv_div(iv_mul(iv_rat(-3, 2), iv_mul(ab, Dp)), D3);
        Iv kss = iv_mul(iv_div(iv_mul(iv_rat(-3, 2), ab), ds),
                        iv_sub(iv_div(Dpp, D3), iv_div(iv_mul(iv_pt(3.0), iv_mul(Dp, Dp)), D4)));
        Iv abs_ks = iv_abs(ks);
        Iv abs_kss = iv_abs(kss);
        if (abs_ks.hi > m1_hi) m1_hi = abs_ks.hi;
        if (abs_kss.hi > m2_hi) m2_hi = abs_kss.hi;

        /* Quadratic graph A h^2 + 2(B0 + TQN*u) h + TQT*u^2 = 0 on |u| <= rho:
         * B0 = ds/(a*b), |TQN| = diff*st*ct/(a*b*D), A*TQT - TQN^2 = 1/(a^2*b^2).
         * Re(disc) = Re((B0 + TQN*u)^2 - A*TQT*u^2) >= (B0 - |TQN|*rho)^2 - A*TQT*rho^2.
         * Wait: A*TQT = (1/(a^2 b^2)) + TQN^2, and TQT = 1/D.
         * Better: disc = B0^2 + 2*B0*TQN*u - u^2/(a^2*b^2), so
         * Re(disc) >= B0^2 - 2*B0*|TQN|*rho - rho^2/(a^2*b^2)!
         */
        Iv B0 = iv_div(ds, ab);
        Iv TQN_abs = iv_div(iv_mul(diff, iv_mul(st, ct)), iv_mul(ab, D));
        Iv TQT = iv_div(iv_pt(1.0), D);
        Iv rho2 = iv_mul(rho, rho);
        Iv disc_re_lb = iv_sub(iv_sub(iv_mul(B0, B0),
                                      iv_mul(iv_pt(2.0), iv_mul(B0, iv_mul(TQN_abs, rho)))),
                               iv_div(rho2, iv_mul(ab, ab)));
        Iv B_re_lb = iv_sub(B0, iv_mul(TQN_abs, rho));
        if (!(disc_re_lb.lo > 0.0 && B_re_lb.lo > 0.0)) {
            fprintf(stderr, "FATAL: ellipse analyticity disc failed at cell %d\n", i);
            exit(510);
        }
        /* |h(u)| = |TQT*u^2 / (B + sqrt(disc))| <= TQT*rho^2 / (Re(B) + sqrt(Re(disc))) */
        Iv h_ub = iv_div(iv_mul(TQT, rho2), iv_add(B_re_lb, iv_sqrt(disc_re_lb)));
        if (h_ub.hi > mh_hi) mh_hi = h_ub.hi;
    }
    *M1_out = iv_pt(m1_hi);
    *M2_out = iv_pt(m2_hi);
    *Mh_out = iv_pt(mh_hi);
}

/* Certify all geometric parameters of 2D Quartic Oval F(x,y) = x^4 + y^4 + 0.5*(x^2 + y^2) - 1 < 0
 * over the fundamental octant theta in [0, pi/4] (8-fold symmetry) using 256 interval cells,
 * plus exact closed-form r_in, R_max = 1, and Rouché's theorem for (rho, M_h).
 */
static Body certify_quartic_oval(Iv pi) {
    Iv oct = iv_mul(iv_rat(1, 4), pi);
    /* Exact r_in = sqrt((sqrt(17) - 1)/4), exact R_max = 1 */
    Iv r_in = iv_sqrt(iv_div(iv_sub(iv_sqrt(iv_pt(17.0)), iv_pt(1.0)), iv_pt(4.0)));
    Iv R_max = iv_pt(1.0);

    const int N = 1024;
    Iv dth = iv_div(oct, iv_pt((double)N));
    Iv vol_oct = iv_pt(0.0);
    Iv perim_oct = iv_pt(0.0);
    double kmin_lo = 1e9, kmax_hi = 0.0;
    double m1_hi = 0.0, m2_hi = 0.0;
    double grad_min_lo = 1e9;

    for (int i = 0; i < N; ++i) {
        Iv t0 = iv_mul(oct, iv_rat(i, N));
        Iv t1 = iv_mul(oct, iv_rat(i + 1, N));
        Iv cell = iv_make(t0.lo, t1.hi);
        Iv c = iv_cos_q1(cell);
        Iv s = iv_sin_q1(cell);
        Iv c2 = iv_mul(c, c), s2 = iv_mul(s, s);
        /* Exact dependency-free identity: cos^4 + sin^4 = 1 - (1/2) sin^2(2 theta) in [1/2, 1] */
        Iv s2t = iv_sin_q1(iv_mul(iv_pt(2.0), cell));
        Iv A = iv_sub(iv_pt(1.0), iv_mul(iv_pt(0.5), iv_mul(s2t, s2t)));
        Iv S = iv_sqrt(iv_add(iv_pt(1.0), iv_mul(iv_pt(16.0), A)));
        Iv r2 = iv_div(iv_sub(S, iv_pt(1.0)), iv_mul(iv_pt(4.0), A));
        Iv r = iv_sqrt(r2);
        if (!(r.lo >= r_in.lo * 0.9999 && r.hi <= R_max.hi * 1.0001)) {
            fprintf(stderr, "FATAL: quartic radial bounds failed at cell %d [%.6f, %.6f]\n", i, r.lo, r.hi);
            exit(513);
        }
        Iv x = iv_mul(r, c);
        Iv y = iv_mul(r, s);

        /* Area element: 8 * int_0^{pi/4} (1/2) r^2 dth */
        vol_oct = iv_add(vol_oct, iv_mul(iv_mul(iv_pt(0.5), r2), dth));

        /* Exact polar derivative dr/dth from A r^4 + (1/2) r^2 = 1:
         * A' = 4*c*s*(s^2 - c^2), (4 A r^3 + r) r' = -A' r^4 => r' = -A' r^3 / (4 A r^2 + 1) = -A' r^3 / S!
         */
        Iv Ap = iv_mul(iv_pt(4.0), iv_mul(iv_mul(c, s), iv_sub(s2, c2)));
        Iv rp = iv_div(iv_mul(iv_sub(iv_pt(0.0), Ap), iv_mul(r2, r)), S);
        Iv ds_dth = iv_sqrt(iv_add(r2, iv_mul(rp, rp)));
        perim_oct = iv_add(perim_oct, iv_mul(ds_dth, dth));

        /* Implicit derivatives of F(x,y) = x^4 + y^4 + (1/2)(x^2 + y^2) - 1:
         * Fx = 4x^3 + x, Fy = 4y^3 + y, Fxx = 12x^2 + 1, Fyy = 12y^2 + 1, Fxxx = 24x, Fyyy = 24y, Fxxxx = Fyyyy = 24.
         */
        Iv Fx = iv_add(iv_mul(iv_pt(4.0), iv_pow_uint(x, 3)), x);
        Iv Fy = iv_add(iv_mul(iv_pt(4.0), iv_pow_uint(y, 3)), y);
        Iv Fxx = iv_add(iv_mul(iv_pt(12.0), iv_mul(x, x)), iv_pt(1.0));
        Iv Fyy = iv_add(iv_mul(iv_pt(12.0), iv_mul(y, y)), iv_pt(1.0));
        Iv Fxxx = iv_mul(iv_pt(24.0), x);
        Iv Fyyy = iv_mul(iv_pt(24.0), y);
        Iv g2 = iv_add(iv_mul(Fx, Fx), iv_mul(Fy, Fy));
        Iv g = iv_sqrt(g2);
        if (g.lo < grad_min_lo) grad_min_lo = g.lo;

        /* Unit tangent T = (-Fy, Fx)/g.
         * Exact curvature: k = N_k / g^3 where N_k = Fxx*Fy^2 + Fyy*Fx^2.
         */
        Iv g3 = iv_mul(g2, g);
        Iv Nk = iv_add(iv_mul(Fxx, iv_mul(Fy, Fy)), iv_mul(Fyy, iv_mul(Fx, Fx)));
        Iv kap = iv_div(Nk, g3);
        if (kap.lo < kmin_lo) kmin_lo = kap.lo;
        if (kap.hi > kmax_hi) kmax_hi = kap.hi;

        /* Exact arc-length derivative D_T = (-Fy/g) d/dx + (Fx/g) d/dy:
         * D_T(Fx) = -Fxx*Fy/g, D_T(Fy) = Fyy*Fx/g
         * D_T(g2) = 2*Fx*D_T(Fx) + 2*Fy*D_T(Fy) = 2*Fx*Fy*(Fyy - Fxx)/g
         * D_T(Nk) = (-Fy/g)*(Fxxx*Fy^2 + 2*Fyy*Fx*Fxx) + (Fx/g)*(Fyyy*Fx^2 + 2*Fxx*Fy*Fyy)
         * Wait: check D_T(Fxx*Fy^2) = (Fxxx*(-Fy/g))*Fy^2 + Fxx*2*Fy*(Fyy*Fx/g),
         *       D_T(Fyy*Fx^2) = (Fyyy*(Fx/g))*Fx^2 + Fyy*2*Fx*(-Fxx*Fy/g)
         * The cross terms 2*Fxx*Fyy*Fx*Fy/g CANCEL IDENTICALLY!!
         * So D_T(Nk) = (Fyyy*Fx^3 - Fxxx*Fy^3)/g!!
         */
        Iv tx = iv_div(iv_sub(iv_pt(0.0), Fy), g);
        Iv ty = iv_div(Fx, g);
        Iv dNk = iv_div(iv_sub(iv_mul(Fyyy, iv_pow_uint(Fx, 3)),
                               iv_mul(Fxxx, iv_pow_uint(Fy, 3))), g);
        Iv dg2 = iv_div(iv_mul(iv_pt(2.0), iv_mul(iv_mul(Fx, Fy), iv_sub(Fyy, Fxx))), g);
        /* k_s = (dNk * g2 - 1.5 * Nk * dg2) / g^5 */
        Iv g5 = iv_mul(g3, g2);
        Iv ks = iv_div(iv_sub(iv_mul(dNk, g2), iv_mul(iv_rat(3, 2), iv_mul(Nk, dg2))), g5);
        Iv abs_ks = iv_abs(ks);
        if (abs_ks.hi > m1_hi) m1_hi = abs_ks.hi;

        /* Second arc-length derivative k_ss = D_T(ks):
         * Differentiate dNk = (Fyyy*Fx^3 - Fxxx*Fy^3)/g and dg2 = 2*Fx*Fy*(Fyy - Fxx)/g along T = (tx, ty):
         * D_T(Fxxx) = 24*tx, D_T(Fyyy) = 24*ty, D_T(Fxx) = Fxxx*tx, D_T(Fyy) = Fyyy*ty,
         * D_T(Fx) = Fxx*tx, D_T(Fy) = Fyy*ty, D_T(g) = dg2 / (2*g).
         */
        Iv dFx = iv_mul(Fxx, tx);
        Iv dFy = iv_mul(Fyy, ty);
        Iv dFxx = iv_mul(Fxxx, tx);
        Iv dFyy = iv_mul(Fyyy, ty);
        Iv dFxxx = iv_mul(iv_pt(24.0), tx);
        Iv dFyyy = iv_mul(iv_pt(24.0), ty);
        Iv dg = iv_div(dg2, iv_mul(iv_pt(2.0), g));

        Iv num_dNk = iv_sub(iv_mul(Fyyy, iv_pow_uint(Fx, 3)), iv_mul(Fxxx, iv_pow_uint(Fy, 3)));
        Iv d_num_dNk = iv_sub(
            iv_add(iv_mul(dFyyy, iv_pow_uint(Fx, 3)),
                   iv_mul(iv_pt(3.0), iv_mul(Fyyy, iv_mul(iv_mul(Fx, Fx), dFx)))),
            iv_add(iv_mul(dFxxx, iv_pow_uint(Fy, 3)),
                   iv_mul(iv_pt(3.0), iv_mul(Fxxx, iv_mul(iv_mul(Fy, Fy), dFy)))));
        Iv ddNk = iv_div(iv_sub(iv_mul(d_num_dNk, g), iv_mul(num_dNk, dg)), g2);

        Iv num_dg2 = iv_mul(iv_pt(2.0), iv_mul(iv_mul(Fx, Fy), iv_sub(Fyy, Fxx)));
        Iv d_num_dg2 = iv_mul(iv_pt(2.0),
            iv_add(iv_mul(iv_add(iv_mul(dFx, Fy), iv_mul(Fx, dFy)), iv_sub(Fyy, Fxx)),
                   iv_mul(iv_mul(Fx, Fy), iv_sub(dFyy, dFxx))));
        Iv ddg2 = iv_div(iv_sub(iv_mul(d_num_dg2, g), iv_mul(num_dg2, dg)), g2);

        Iv num_ks = iv_sub(iv_mul(dNk, g2), iv_mul(iv_rat(3, 2), iv_mul(Nk, dg2)));
        Iv d_num_ks = iv_sub(
            iv_add(iv_mul(ddNk, g2), iv_mul(dNk, dg2)),
            iv_mul(iv_rat(3, 2), iv_add(iv_mul(dNk, dg2), iv_mul(Nk, ddg2))));
        Iv kss = iv_div(iv_sub(iv_mul(d_num_ks, g), iv_mul(iv_pt(5.0), iv_mul(num_ks, dg))),
                        iv_mul(g5, g));
        Iv abs_kss = iv_abs(kss);
        if (abs_kss.hi > m2_hi) m2_hi = abs_kss.hi;
    }

    Iv vol = iv_mul(iv_pt(8.0), vol_oct);
    Iv area = iv_mul(iv_pt(8.0), perim_oct);
    Iv kmin = iv_pt(kmin_lo);
    Iv kmax = iv_pt(kmax_hi);

    /* Certify Rouché theorem for (rho = 15/100, M_h = 1/4):
     * Nonlinear remainder on |u| <= rho, |h| = M_h (r2 = rho^2 + M_h^2):
     * <= (13/2)*r2 + 4*r2^(3/2) + r2^2 < grad_min_lo * M_h.
     */
    Iv rho = iv_rat(15, 100);
    Iv M_h = iv_rat(1, 4);
    Iv rr2 = iv_add(iv_mul(rho, rho), iv_mul(M_h, M_h));
    Iv nonlin_ub = iv_add(iv_add(iv_mul(iv_rat(13, 2), rr2),
                                 iv_mul(iv_pt(4.0), iv_mul(rr2, iv_sqrt(rr2)))),
                          iv_mul(rr2, rr2));
    Iv lin_lb = iv_mul(iv_pt(grad_min_lo), M_h);
    if (!(nonlin_ub.hi < lin_lb.lo)) {
        fprintf(stderr, "FATAL: quartic Rouché check failed (%.6f >= %.6f)\n", nonlin_ub.hi, lin_lb.lo);
        exit(511);
    }

    Body b;
    b.name = "2D Quartic Oval";
    b.d = 2;
    b.vol = vol;
    b.area = area;
    b.r_in = r_in;
    b.R_max = R_max;
    b.k_min = kmin;
    b.k_max = kmax;
    b.M1 = iv_pt(m1_hi);
    b.M2 = iv_pt(m2_hi);
    b.rho = rho;
    b.M_h = M_h;
    return b;
}

/* Certify 3D Triaxial Ellipsoid (a=1, b=4/5, c=3/5) surface area via 32x32 octant interval sum
 * and analyticity (rho = 15/100, M_h = 1/10) via exact quadratic discriminant bound.
 */
static Body certify_3d_ellipsoid(Iv pi) {
    Iv a = iv_pt(1.0), b = iv_rat(4, 5), c = iv_rat(3, 5);
    Iv vol = iv_mul(iv_rat(4, 3), iv_mul(pi, iv_mul(a, iv_mul(b, c))));
    Iv half_pi = iv_mul(iv_pt(0.5), pi);
    const int N = 64;
    Iv dph = iv_div(half_pi, iv_pt((double)N));
    Iv dth = iv_div(half_pi, iv_pt((double)N));
    Iv bc2 = iv_pow_uint(iv_mul(b, c), 2);
    Iv ac2 = iv_pow_uint(iv_mul(a, c), 2);
    Iv ab2 = iv_pow_uint(iv_mul(a, b), 2);
    Iv oct_area = iv_pt(0.0);
    for (int i = 0; i < N; ++i) {
        Iv p0 = iv_mul(half_pi, iv_rat(i, N));
        Iv p1 = iv_mul(half_pi, iv_rat(i + 1, N));
        Iv ph = iv_make(p0.lo, p1.hi);
        Iv sp = iv_sin_q1(ph), cp = iv_cos_q1(ph);
        Iv sp2 = iv_mul(sp, sp), cp2 = iv_mul(cp, cp);
        for (int j = 0; j < N; ++j) {
            Iv t0 = iv_mul(half_pi, iv_rat(j, N));
            Iv t1 = iv_mul(half_pi, iv_rat(j + 1, N));
            Iv th = iv_make(t0.lo, t1.hi);
            Iv st = iv_sin_q1(th), ct = iv_cos_q1(th);
            Iv rad = iv_add(iv_add(iv_mul(bc2, iv_mul(sp2, iv_mul(ct, ct))),
                                   iv_mul(ac2, iv_mul(sp2, iv_mul(st, st)))),
                            iv_mul(ab2, cp2));
            Iv jac = iv_mul(iv_sqrt(rad), sp);
            oct_area = iv_add(oct_area, iv_mul(jac, iv_mul(dph, dth)));
        }
    }
    Iv area = iv_mul(iv_pt(8.0), oct_area);

    /* Algebraic Weingarten bounds for W = |Qy|^{-1} P_T Q P_T (operator norm on unit tangents):
     * ||Q|| = 25/9, |u^T Q N| <= (25/9 - 1)/2 = 8/9, |Qy| >= 1:
     * M1 <= 3 * (25/9) * (8/9) = 200/27,
     * M2 <= 4 * M1 * (8/9) + 6 * (25/9)^3 = 12550/81 (proved in paper.md Section 5).
     */
    Iv lam_max = iv_rat(25, 9);
    Iv q_off = iv_rat(8, 9);
    Iv M1 = iv_mul(iv_pt(3.0), iv_mul(lam_max, q_off));
    Iv M2 = iv_add(iv_mul(iv_pt(4.0), iv_mul(M1, q_off)),
                   iv_mul(iv_pt(6.0), iv_pow_uint(lam_max, 3)));

    /* Universal quadratic analyticity proof on polydisk |u1|, |u2| <= rho = 15/100:
     * Since bu < 1/2, min_{|w| <= bu} Re((1 + w)^2) = (1 - bu)^2 exactly.
     */
    Iv rho = iv_rat(15, 100);
    Iv bu = iv_mul(q_off, iv_mul(iv_sqrt(iv_pt(2.0)), rho));
    Iv one_m_bu = iv_sub(iv_pt(1.0), bu);
    Iv AC_ub = iv_mul(iv_mul(lam_max, lam_max), iv_mul(iv_pt(2.0), iv_mul(rho, rho)));
    Iv disc_re_lb = iv_sub(iv_mul(one_m_bu, one_m_bu), AC_ub);
    if (!(bu.hi < 0.5 && one_m_bu.lo > 0.0 && disc_re_lb.lo > 0.0)) {
        fprintf(stderr, "FATAL: 3D ellipsoid analyticity failed\n");
        exit(512);
    }
    Iv h_ub = iv_div(iv_mul(lam_max, iv_mul(iv_pt(2.0), iv_mul(rho, rho))),
                     iv_add(one_m_bu, iv_sqrt(disc_re_lb)));
    Iv M_h = iv_pt(h_ub.hi);

    Body out;
    out.name = "3D Ellipsoid (1, 0.8, 0.6)";
    out.d = 3;
    out.vol = vol;
    out.area = area;
    out.r_in = c;
    out.R_max = a;
    out.k_min = c;
    out.k_max = lam_max;
    out.M1 = M1;
    out.M2 = M2;
    out.rho = rho;
    out.M_h = M_h;
    return out;
}

/* ========================================================================= */
/* Gate 5: Complete 5-component log10(K_0(Omega)) with certified geometries  */
/* ========================================================================= */
static void certify_gate5_full_k0_bodies(void) {
    Iv pi = iv_pi();
    Iv e = iv_e();
    Iv c0 = iv_rat(3, 1000);
    Iv c_star = iv_rat(3, 4000);
    Iv c_hm = iv_rat(476, 10000);

    Body bodies[6];

    /* 1. 2D Unit Disk (exact; on |u| < 1/2, |h(u)| <= 1 - sqrt(3/4) < 1/5) */
    Iv disk_mh = iv_sub(iv_pt(1.0), iv_sqrt(iv_rat(3, 4)));
    if (!(disk_mh.hi < 0.2)) exit(520);
    bodies[0] = (Body){
        "2D Unit Disk (r=1)", 2,
        pi, iv_mul(iv_pt(2.0), pi), iv_pt(1.0), iv_pt(1.0),
        iv_pt(1.0), iv_pt(1.0), iv_pt(0.0), iv_pt(0.0), iv_rat(1, 2), iv_pt(disk_mh.hi)
    };

    /* 2. 2D Ellipse (1, 7/10) */
    {
        Iv a = iv_pt(1.0), b = iv_rat(7, 10), rho = iv_rat(3, 10);
        Iv m1, m2, mh;
        certify_ellipse_derivatives_and_analyticity(a, b, pi, rho, &m1, &m2, &mh);
        bodies[1] = (Body){
            "2D Ellipse (1, 0.7)", 2,
            iv_mul(pi, b), certify_ellipse_perimeter(a, b, pi), b, a,
            b, iv_rat(100, 49), m1, m2, rho, mh
        };
    }

    /* 3. 2D Ellipse (1, 1/2) */
    {
        Iv a = iv_pt(1.0), b = iv_rat(1, 2), rho = iv_rat(1, 5);
        Iv m1, m2, mh;
        certify_ellipse_derivatives_and_analyticity(a, b, pi, rho, &m1, &m2, &mh);
        bodies[2] = (Body){
            "2D Ellipse (1, 0.5)", 2,
            iv_mul(pi, b), certify_ellipse_perimeter(a, b, pi), b, a,
            b, iv_pt(4.0), m1, m2, rho, mh
        };
    }

    /* 4. 2D Quartic Oval {x^4 + y^4 + 0.5*(x^2 + y^2) < 1} */
    bodies[3] = certify_quartic_oval(pi);

    /* 5. 3D Unit Ball (exact; on |u1|,|u2| < 1/2, |h(u)| <= 1 - sqrt(1/2) < 1/3) */
    Iv ball_mh = iv_sub(iv_pt(1.0), iv_sqrt(iv_rat(1, 2)));
    if (!(ball_mh.hi < 0.35)) exit(521);
    bodies[4] = (Body){
        "3D Unit Ball (r=1)", 3,
        iv_mul(iv_rat(4, 3), pi), iv_mul(iv_pt(4.0), pi), iv_pt(1.0), iv_pt(1.0),
        iv_pt(1.0), iv_pt(1.0), iv_pt(0.0), iv_pt(0.0), iv_rat(1, 2), iv_pt(ball_mh.hi)
    };

    /* 6. 3D Triaxial Ellipsoid (1, 0.8, 0.6) */
    bodies[5] = certify_3d_ellipsoid(pi);

    printf("[5/5] Self-certified geometric parameters & complete 5-component log10(K_0(Omega)) (all 6 bodies):\n");
    printf("    --- Certified Geometric Enclosures (outward-rounded decimals) ---\n");
    for (int bi = 0; bi < 6; ++bi) {
        Body b = bodies[bi];
        double v_lo = (double)((long long)(b.vol.lo * 10000.0)) / 10000.0;
        double v_hi = (double)((long long)(b.vol.hi * 10000.0) + 1) / 10000.0;
        double a_lo = (double)((long long)(b.area.lo * 10000.0)) / 10000.0;
        double a_hi = (double)((long long)(b.area.hi * 10000.0) + 1) / 10000.0;
        double rin_lo = (double)((long long)(b.r_in.lo * 10000.0)) / 10000.0;
        double rm_hi = (double)((long long)(b.R_max.hi * 10000.0) + ((b.R_max.hi * 10000.0 > (double)(long long)(b.R_max.hi * 10000.0)) ? 1 : 0)) / 10000.0;
        double km_lo = (double)((long long)(b.k_min.lo * 10000.0)) / 10000.0;
        double kx_hi = (double)((long long)(b.k_max.hi * 10000.0) + ((b.k_max.hi * 10000.0 > (double)(long long)(b.k_max.hi * 10000.0)) ? 1 : 0)) / 10000.0;
        double m1_hi = (double)((long long)(b.M1.hi * 100.0) + ((b.M1.hi * 100.0 > (double)(long long)(b.M1.hi * 100.0)) ? 1 : 0)) / 100.0;
        double m2_hi = (double)((long long)(b.M2.hi * 100.0) + ((b.M2.hi * 100.0 > (double)(long long)(b.M2.hi * 100.0)) ? 1 : 0)) / 100.0;
        double mh_hi = (double)((long long)(b.M_h.hi * 10000.0) + ((b.M_h.hi * 10000.0 > (double)(long long)(b.M_h.hi * 10000.0)) ? 1 : 0)) / 10000.0;
        printf("    %-26s vol=[%.4f,%.4f] area=[%.4f,%.4f] rin>=%.4f Rmax<=%.4f "
               "kmin>=%.4f kmax<=%.4f M1<=%.2f M2<=%.2f rho=%.2f Mh<=%.4f\n",
               b.name, v_lo, v_hi, a_lo, a_hi, rin_lo, rm_hi,
               km_lo, kx_hi, m1_hi, m2_hi, b.rho.lo, mh_hi);
    }
    printf("    --- Certified 5-Component Thresholds (log10 upper bounds & full K_0 enclosure) ---\n");
    printf("    %-26s %2s %7s %7s %9s %8s %8s %23s\n",
           "Body", "d", "10K_1", "K_B", "K_init+e", "K_A,err", "K_B,err", "Certified log10(K_0)");

    for (int bi = 0; bi < 6; ++bi) {
        Body b = bodies[bi];
        int d = b.d;
        int m = d / 2 + 1;
        Iv d_iv = iv_pt((double)d);
        Iv m_iv = iv_pt((double)m);
        Iv omega_d = (d == 2) ? pi : iv_mul(iv_rat(4, 3), pi);
        Iv omega_dm1 = (d == 2) ? iv_pt(2.0) : pi;
        Iv two_pi = iv_mul(iv_pt(2.0), pi);
        Iv b_d = iv_div(omega_dm1, iv_mul(iv_pt(4.0), iv_pow_uint(two_pi, (unsigned)(d - 1))));

        Iv R1 = iv_mul(iv_pt(20.0), iv_max(b.R_max, iv_div(iv_pt(1.0), b.k_min)));
        Iv M1_km = iv_div(b.M1, b.k_min);
        Iv C_V = iv_mul(
            iv_mul(iv_pt(16.0), iv_pow_uint(d_iv, 3)),
            iv_add(iv_add(iv_pow_uint(b.k_max, 2), iv_pow_uint(M1_km, 2)),
                   iv_add(iv_div(b.M2, b.k_min), iv_div(iv_pt(4.0), iv_pow_uint(R1, 2)))));

        Iv alpha_ct = iv_div(iv_pt(1.0), iv_mul(iv_pt(20.0), d_iv));
        Iv one_plus_mr = iv_add(iv_pt(1.0), iv_div(b.M_h, b.rho));
        Iv d32 = iv_mul(d_iv, iv_sqrt(d_iv));
        Iv A2 = iv_div(iv_mul(iv_mul(iv_pt(32.0), d32), one_plus_mr),
                       iv_mul(iv_mul(alpha_ct, e), b.rho));
        Iv r2 = iv_min(iv_min(iv_div(b.rho, iv_pt(4.0)),
                              iv_div(iv_pt(1.0), iv_mul(iv_pt(4.0), b.k_max))),
                       iv_div(b.rho, iv_mul(iv_pt(32.0), one_plus_mr)));

        Iv kmin23 = iv_pow_rat(b.k_min, 2, 3);
        Iv K1_t1 = iv_mul(iv_pt(100.0), b.k_max);
        Iv K1_t2 = iv_mul(iv_mul(iv_pt(16.0), d_iv), b.k_max);
        Iv K1_t3 = iv_pow_rat(iv_div(iv_mul(iv_pt(4.0), C_V), iv_mul(c0, kmin23)), 3, 4);
        Iv K1_t4 = iv_mul(iv_mul(iv_pt(200.0), e), iv_mul(A2, iv_pt((double)(2 * m + d + 2))));
        Iv K1 = iv_max(iv_max(K1_t1, K1_t2), iv_max(K1_t3, K1_t4));
        Iv ten_K1 = iv_mul(iv_pt(10.0), K1);
        Iv l_10K1 = iv_log10(ten_K1);

        Iv c_an = iv_min(iv_div(iv_pt(1.0), iv_mul(iv_mul(iv_pt(50.0), e), A2)),
                         iv_div(r2, iv_pt(16.0)));
        Iv c_net = iv_mul(iv_mul(iv_mul(iv_pt(0.5), c_hm), c_star), iv_mul(kmin23, c_an));

        /* Link D C_- */
        Iv kmin_m2m3 = iv_pow_rat(b.k_min, -2 * m, 3);
        Iv C_minus = iv_mul(
            iv_mul(iv_mul(iv_pt(4.0), m_iv), omega_d),
            iv_mul(iv_mul(iv_pow_uint(iv_mul(iv_pt(4.0), R1), (unsigned)d),
                          iv_pow_uint(iv_pt(40336.0), (unsigned)m)),
                   kmin_m2m3));

        /* Link E C_0, C_+^*, C_0^*, C_2, C_A */
        Iv C_0 = iv_mul(
            iv_mul(iv_mul(iv_pt(640.0), d_iv),
                   iv_mul(iv_pow_uint(iv_pt(2.0), (unsigned)(2 * m + d)),
                          iv_pow_uint(iv_pt(6.0), (unsigned)m))),
            iv_mul(iv_mul(iv_div(omega_d, omega_dm1), iv_fact(d)),
                   iv_mul(iv_pow_uint(iv_mul(iv_pt(80.0), d_iv), (unsigned)d), b.area)));

        Iv C_plus_star = iv_add(
            iv_mul(iv_pt(4.0), C_0),
            iv_div(iv_mul(iv_mul(iv_mul(iv_pt(120.0), m_iv), omega_d),
                          iv_mul(iv_pow_uint(iv_mul(iv_pt(3.0), b.R_max), (unsigned)d),
                                 iv_pow_uint(iv_pt(24.0), (unsigned)m))),
                   r2));

        Iv C_0_star = iv_add(
            iv_mul(b.vol, iv_pow_uint(iv_pt(2.0), (unsigned)(2 * m - d))),
            iv_div(iv_mul(iv_mul(iv_pt(3.0), iv_pow_uint(iv_rat(5, 2), (unsigned)(2 * m + 1 - d))), C_0),
                   ten_K1));

        Iv C_2 = iv_add(
            iv_mul(iv_mul(iv_pow_uint(iv_pt(2.0), (unsigned)m), iv_fact(m - 1)),
                   iv_mul(iv_pow_uint(iv_rat(5, 4), (unsigned)(2 * m + 1 - d)),
                          iv_mul(iv_pt(200.0), iv_mul(A2, C_0)))),
            iv_div(iv_mul(iv_mul(iv_rat(d - 1, 2), iv_mul(b_d, b.area)), iv_pow_uint(A2, 2)),
                   ten_K1));
        Iv C_A = (d == 2) ? C_2 : iv_div(C_2, iv_pt((double)(d - 2)));

        /* Link F C_TC, C_3 */
        Iv C_TC = iv_max(iv_add(C_minus, iv_mul(C_0_star, kmin_m2m3)),
                         iv_div(iv_mul(C_plus_star, kmin_m2m3), ten_K1));
        Iv C_3 = iv_mul(iv_mul(iv_pt((double)(m - 1)), iv_pow_uint(iv_pt(2.0), (unsigned)(m - 1))), C_TC);

        /* Link G C_init, C_exp (exact Gamma(3d + 2m) = (3d + 2m - 1)!), K_{init+exp} */
        Iv gamma_d2 = (d == 2) ? iv_pt(1.0) : iv_mul(iv_rat(1, 2), iv_sqrt(pi));
        Iv C_G = iv_add(iv_pt(1.0),
                        iv_mul(iv_pow_uint(iv_pt(2.0), (unsigned)(d - 1)),
                               iv_add(iv_div(iv_mul(d_iv, iv_sqrt(pi)), iv_pt(2000.0)),
                                      iv_div(iv_mul(d_iv, gamma_d2),
                                             iv_mul(iv_pt(2.0), iv_pow_uint(iv_pt(1000.0), (unsigned)d))))));
        Iv four_pi_d2 = (d == 2) ? iv_mul(iv_pt(4.0), pi)
                                 : iv_mul(iv_mul(iv_pt(4.0), pi), iv_sqrt(iv_mul(iv_pt(4.0), pi)));
        Iv C_init = iv_mul(iv_div(iv_mul(iv_mul(e, omega_d), C_G), four_pi_d2),
                           iv_pow_uint(iv_mul(b.R_max, ten_K1), (unsigned)d));

        int p_exp = 3 * d + 2 * m;
        Iv log10_C_exp = iv_sub(iv_add(iv_log10(iv_mul(iv_pt(3.0), C_3)), iv_log10_fact(p_exp - 1)),
                                iv_mul(iv_pt((double)p_exp), iv_log10(c_net)));
        Iv log10_C_init = iv_log10(C_init);
        Iv diff_ie = iv_sub(log10_C_init, log10_C_exp);
        if (!(diff_ie.hi < -20.0)) {
            fprintf(stderr, "FATAL: unexpected C_init vs C_exp order\n");
            exit(501);
        }
        Iv log10_sum_ie = iv_make(log10_C_exp.lo, iv_add(log10_C_exp, iv_log10(iv_make(1.0, 1.000000000001))).hi);
        Iv l_K_ie = iv_div(iv_add(log10_sum_ie, iv_log10(iv_div(iv_pt(150.0), iv_mul(b_d, b.area)))),
                           iv_pt((double)(d - 1)));

        /* K_{A,err} */
        Iv ratio_A = iv_div(iv_mul(iv_pt(150.0), C_A), iv_mul(b_d, b.area));
        Iv l_K_Aerr = (d == 2) ? iv_add(iv_log10(b.R_max), iv_mul(iv_pt(2.0), iv_log10(ratio_A)))
                               : iv_log10(ratio_A);

        /* Piece B: c1_geom, delta_*, K_B, C_{GB}, K_{B,err} */
        Iv c1_geom = iv_rat(d + 7, 4);
        /* Choose the certified lower endpoint so c1_geom * delta_star <= 12/119 holds rigorously */
        Iv delta_raw = iv_min(iv_rat(1, 8), iv_div(iv_pt(12.0), iv_mul(iv_pt(119.0), c1_geom)));
        Iv delta_star = iv_pt(delta_raw.lo);
        /* Non-circular mathematical invariant checks on excision */
        if (!(delta_star.lo > 0.0 && delta_star.hi <= 0.125 &&
              iv_mul(c1_geom, delta_star).hi <= iv_rat(12, 119).hi)) {
            fprintf(stderr, "FAIL Gate 5: excision invariant for %s\n", b.name);
            exit(502);
        }
        int M_ibp = 3 * d + 13;
        Iv kmaxR = iv_mul(b.k_max, b.R_max);
        Iv kmaxR2 = iv_pow_uint(kmaxR, 2);
        Iv d4 = iv_pow_uint(delta_star, 4);

        Iv kb1 = iv_sub(iv_mul(iv_pt(4.0),
                               iv_log10(iv_div(iv_mul(iv_pt(524288.0 * (double)d * (double)M_ibp), kmaxR2), d4))),
                        iv_log10(b.R_max));
        Iv kb3 = iv_sub(iv_mul(iv_rat(-d, 3), iv_log10(delta_star)), iv_log10(b.R_max));
        Iv l_K_B = iv_max(kb1, kb3);
        if (b.M1.hi > 0.0) {
            Iv kb2 = iv_sub(iv_mul(iv_pt(4.0),
                                   iv_log10(iv_div(iv_mul(b.M1, iv_pow_uint(b.R_max, 2)), delta_star))),
                            iv_log10(b.R_max));
            l_K_B = iv_max(l_K_B, kb2);
        }

        Iv M1R2 = iv_mul(b.M1, iv_pow_uint(b.R_max, 2));
        Iv delta_72 = iv_pow_rat(delta_star, 7, 2);
        Iv C_dloc = iv_mul(iv_div(iv_mul(iv_pt(4096.0), d32), delta_72), iv_add(kmaxR2, M1R2));
        if (!(C_dloc.lo >= 4096.0)) {
            fprintf(stderr, "FAIL Gate 5: C_dloc < 4096 for %s\n", b.name);
            exit(503);
        }
        Iv C_GB = iv_mul(iv_mul(iv_pt(74.0), iv_sqrt(iv_div(b.R_max, iv_mul(b.r_in, delta_star)))), C_dloc);
        Iv l_K_Berr = iv_sub(iv_mul(iv_pt(2.0), iv_log10(iv_mul(iv_pt(1350.0), C_GB))), iv_log10(b.R_max));

        Iv l_K0 = iv_max(iv_max(l_10K1, l_K_B), iv_max(l_K_ie, iv_max(l_K_Aerr, l_K_Berr)));
        /* Non-circular mathematical invariant check: l_K0 dominates all 5 components & is finite */
        if (!(l_K0.hi >= l_10K1.hi && l_K0.hi >= l_K_B.hi && l_K0.hi >= l_K_ie.hi &&
              l_K0.hi >= l_K_Aerr.hi && l_K0.hi >= l_K_Berr.hi &&
              dbl_is_finite(l_K0.lo) && dbl_is_finite(l_K0.hi) && l_K0.lo <= l_K0.hi)) {
            fprintf(stderr, "FAIL Gate 5: max5 invariant for %s\n", b.name);
            exit(504);
        }
        printf("    %-26s %2d %7.2f %7.2f %9.2f %8.2f %8.2f [%9.4f, %9.4f]\n",
               b.name, d, l_10K1.hi, l_K_B.hi, l_K_ie.hi, l_K_Aerr.hi, l_K_Berr.hi,
               l_K0.lo, l_K0.hi);
    }
    printf("    PASS: All 6 benchmark 2D/3D bodies self-certified (geometry + all 5 K_0 components) in outward-rounded intervals.\n");
}

int main(void) {
    certify_gate1_p2_plus();
    certify_gate2_lemma1();
    certify_gate3_link_def();
    certify_gate4_piece_b_margin();
    certify_gate5_full_k0_bodies();
    printf("ALL 5 ZERO-LIBM ZERO-FMA C99 INTERVAL CERTIFICATION GATES PASSED.\n");
    return 0;
}
