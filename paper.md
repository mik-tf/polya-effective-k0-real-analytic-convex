---
title: "An Effective High-Frequency Threshold for the Dirichlet Pólya Inequality on Real-Analytic Strictly Convex Domains in All Dimensions"
description: "An unconditional effective, zero-compactness exterior scattering-phase upper bound (Piece A) for all real-analytic strictly convex domains with positive lower curvature in all dimensions d >= 2 via Fermi-coordinate complex scaling, paired with an unconditional positive minorant and all-dimension Morawetz-Hankel DtN inequality and a conditional effective Dirichlet Polya threshold K_0(Omega) under an explicit Gaussian-beam approximation hypothesis (H-GB)."
author: "Michaël Perreault"
date: "2026-12-27"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Effective Dirichlet Pólya threshold for analytic convex domains"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be a bounded open strictly convex domain with real-analytic boundary $\partial\Omega \in C^\omega$ and positive lower principal curvature $\kappa_{\min} > 0$, specified by explicit parameters $(|\Omega|, |\partial\Omega|, r_{\mathrm{in}}, R_{\max}, \kappa_{\min}, \kappa_{\max}, M_1, M_2, \rho, M_h)$. Existing high-frequency proofs of the Dirichlet Pólya inequality $N_D(\Omega, k^2) < W_d(\Omega, k^2)$ for general smooth convex bodies rely on non-effective microlocal or compactness remainders and yield no computable threshold $K_0(\Omega)$. We prove unconditionally an effective, zero-compactness exterior scattering-phase upper bound (Piece A) with fully expanded constants in those ten parameters via globally blended normal-coordinate complex scaling, an elementary cubic resonance-free resolvent bound, Fermi-coordinate Schatten-class Combes-Thomas telescoping with a continuous boundary-distance pivot, Nevanlinna's Two-Constants theorem, reality normalization at $\tau_0 = -k^2$, and a heat-trace initial bound. We also prove unconditionally the positive trace-class minorant $\mathrm{Tr}(Q_2^+(k))$ ($4\bar P_2^+ = 119/100$), the coherent-state resolution and Blaschke rolling-ball separation, the large-argument Nicholson-Watson Hankel bounds, and a self-contained all-dimension Morawetz-Rellich and Nicholson-Watson Dirichlet-to-Neumann inequality. Conditional on an explicit effective Gaussian-beam approximation hypothesis (H-GB) governing the mirror-law reflected packet, shadow packet, and time-reversed packet overlaps, combining these bounds with the Dirichlet inside-outside duality of [Per26e] yields an effective threshold $K_0(\Omega)$ above which $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - (1/20) B_d(\Omega, k^2) < W_d(\Omega, k^2)$. Self-certifying all ten parameters and all unconditional Piece A thresholds in outward-rounded zero-`libm`, zero-FMA IEEE-754 interval arithmetic (`-O0 == -O2 == UBSan`) yields $\log_{10} K_{A,\mathrm{dom}}(\Omega) \approx 101.88$ to $162.23$ across six 2D and 3D real-analytic benchmark bodies; the real-analytic hypothesis is sharp for the Two-Constants mechanism at Gevrey index $s = 3/2$. The algebraic, rational-arithmetic, and five-component max assembly is machine-checked in standalone zero-Mathlib Lean 4 (44 audited headline declarations out of 106 library theorems, kernel check passed).

**Keywords.** Pólya's conjecture; Dirichlet Laplacian; Weyl asymptotics; effective threshold; real-analytic convex domains; exterior scattering; complex scaling; Lean 4.

*Version 1.1, 2026-12-27 (revises Version 1.0.1 of 2026-12-20: repairs Link C exterior Jacobian accounting, replaces Link E shear charts with Fermi coordinates and an exact two-sided chart-transfer identity, corrects the Link F divided-polynomial identity and Link G Birman-Krein sign, withdraws unproved $C^3$-only and global $O(t^{-M})$ transverse-decay claims in Piece B, corrects the reflected outgoing density and convolution sign, states Parts 2 and 3 of Theorem 1 conditionally on explicit Hypothesis (H-GB), and recertifies unconditional Piece A thresholds in zero-`libm` C99 interval arithmetic). DOI: [10.5281/zenodo.25463532](https://doi.org/10.5281/zenodo.25463532). CC BY 4.0.*

# Introduction, Geometric Parameters, and Main Result {#sec.intro}

Let $d \ge 2$, and let $\Omega \subset \mathbb{R}^d$ be a bounded open strictly convex domain with real-analytic boundary $\partial\Omega \in C^\omega$. Denote the eigenvalues of the Dirichlet Laplacian $-\Delta_\Omega^D$ on $L^2(\Omega)$ (counted with multiplicity) by $0 < \lambda_1(\Omega) < \lambda_2(\Omega) \le \cdots \to +\infty$, and define the eigenvalue counting function
$$N_D(\Omega, k^2) := \#\big\{j \ge 1 : \lambda_j(\Omega) \le k^2\big\}.$$
Let $\omega_n := \pi^{n/2}/\Gamma(n/2 + 1)$ denote the volume of the unit ball in $\mathbb{R}^n$, and define the Weyl volume and boundary terms
$$W_d(\Omega, k^2) := \frac{\omega_d\,|\Omega|}{(2\pi)^d}\,k^d, \qquad B_d(\Omega, k^2) := b_d\,|\partial\Omega|\,k^{d-1}, \qquad b_d := \frac{\omega_{d-1}}{4(2\pi)^{d-1}}.$$
Pólya's conjecture [Pol54] for the Dirichlet Laplacian asserts that $N_D(\Omega, k^2) \le W_d(\Omega, k^2)$ for every $k > 0$. Under Ivrii's open periodic-billiard hypothesis [Ivr80, SV97], the two-term Weyl law $N_D(\Omega, k^2) = W_d(\Omega, k^2) - B_d(\Omega, k^2) + o(k^{d-1})$ gives a full boundary deficit at high frequencies. Unconditionally, the conjecture has been settled for all frequencies on Euclidean balls [FLPS23] and on simply connected planar domains [TW26a], and asymptotically ($k \ge K_0(\Omega)$ with non-effective $K_0$) on smooth convex and large-shadow exterior-nontrapping domains in all dimensions [Per26e, Per26f], building on extremal trigonometric minorants [Vaa85]; however, all previously available proofs for general strictly convex domains in dimensions $d \ge 3$ (and for general high-frequency exterior scattering remainders [PP82, Mel88, Rob92, Rob94, SV97]) invoke non-effective microlocal or compactness arguments that yield no computable formula for the threshold $K_0(\Omega)$.

The purpose of this paper is to remove every compactness and non-effective microlocal step for bounded strictly convex domains with real-analytic boundaries in all dimensions $d \ge 2$, yielding an effective (explicitly computable, zero-compactness) high-frequency threshold $K_0(\Omega)$ directly from a finite list of geometric and real-analyticity parameters. Without loss of generality, translate $\Omega$ so that the origin $0 \in \Omega$ is an interior point (for instance, an incenter of $\Omega$). Let $\hat\nu(y)$ denote the unit outward normal to $\partial\Omega$ at $y \in \partial\Omega$, and let $W_y = d\hat\nu_y$ denote the Weingarten map on $T_y\partial\Omega$. The domain $\Omega$ is parameterized by the following ten explicit positive quantities:

- Global metric parameters: interior volume $|\Omega|$, boundary $(d-1)$-measure $|\partial\Omega|$, inradius $r_{\mathrm{in}} := \mathrm{dist}(0, \partial\Omega) > 0$, and circumradius $R_{\max} := \sup_{x \in \partial\Omega} |x| < \infty$. By convexity and $0 \in \Omega$, we have $0 < r_{\mathrm{in}} \le R_{\max}$ and $x \cdot \hat\nu(x) \ge r_{\mathrm{in}}$ for all $x \in \partial\Omega$.
- Curvature parameters: principal curvatures satisfying $0 < \kappa_{\min} \le \kappa_j(y) \le \kappa_{\max} < \infty$ for all $y \in \partial\Omega$ and $j = 1, \dots, d-1$, together with pointwise operator-norm tangential derivative bounds $M_1 := \|\nabla W\|_{L^\infty(\partial\Omega)}$ and $M_2 := \|\nabla^2 W\|_{L^\infty(\partial\Omega)}$ on unit tangent vectors. Note that $\kappa_{\max} R_{\max} \ge 1$ and $\kappa_{\min} r_{\mathrm{in}} \le 1$.
- Uniform real-analyticity parameters $(\rho, M_h)$ (both of dimension length): at every point $y_0 \in \partial\Omega$, in orthonormal Euclidean coordinates $(u, x_d) \in \mathbb{R}^{d-1} \times \mathbb{R}$ centered at $y_0 = 0$ with outward normal $+e_d$, the boundary $\partial\Omega$ is locally the graph $x_d = h_{y_0}(u)$ with $h_{y_0}(0) = 0$, $\nabla h_{y_0}(0) = 0$, and $D^2 h_{y_0}(0) = -W_{y_0}$, where $h_{y_0}$ extends holomorphically to the complex polydisk $\{u \in \mathbb{C}^{d-1} : |u_j| < \rho\}$ with
  $$\sup_{|u_j| < \rho} |h_{y_0}(u)| \le M_h, \qquad \text{hence} \quad \frac{|\partial^\alpha h_{y_0}(0)|}{\alpha!} \le M_h \rho^{-|\alpha|} \quad \forall \alpha \in \mathbb{N}_0^{d-1}.$$

Before stating our main theorem, we fix the dimensionless numerical parameters and the single global scale threshold that govern the entire proof. Let $s_{\mathrm{ext}}^D(\Omega, k^2) \ge 0$ denote the continuous exterior Dirichlet scattering phase, normalized by $s_{\mathrm{ext}}^D(\Omega, 0^+) = 0$ so that $s_{\mathrm{ext}}^D(\Omega, k^2) = -\xi_{\mathrm{ext}}(k^2)$, where $\xi_{\mathrm{ext}}$ is the Birman-Krein spectral shift function [BK62, Yaf92] for the pair $(-\Delta_{\Omega^c}^D, -\Delta_{\mathbb{R}^d})$. Fix the integer resolvent order
$$m := \lfloor d/2 \rfloor + 1 > d/2 \qquad (m \ge 2 \text{ for all } d \ge 2),$$
the dimensionless constants
$$\theta := \frac{\pi}{8}, \qquad c_0 := \frac{3}{1000}, \qquad c_\delta := 4, \qquad c_* := \frac{c_0}{4} = \frac{3}{4000} = 7.5 \times 10^{-4}, \qquad c_1 := \frac{1}{2}\sin\left(\frac{\pi}{8}\right) > 0.1913,$$
and the single global scale threshold (of dimension $\mathrm{length}^{-1}$, used uniformly throughout Section 2)
$$K_1(\Omega) := \max\!\left(100\,\kappa_{\max},\; 16 d\,\kappa_{\max},\; \left(\frac{4 C_V(\Omega)}{c_0 \kappa_{\min}^{2/3}}\right)^{3/4},\; 200 e A_2(\Omega)\,(2m + d + 2)\right),$$
where $C_V(\Omega) := 16 d^3(\kappa_{\max}^2 + M_1^2/\kappa_{\min}^2 + M_2/\kappa_{\min} + 4/R_1^2)$ (with $R_1 := 20\max(R_{\max}, \kappa_{\min}^{-1})$) is the explicit complex-scaling potential bound of Section 2.1 and $A_2(\Omega) := 5000 d^5 (1 + M_h/\rho)/\rho$ (of dimension $\mathrm{length}^{-1}$) is the explicit Fermi-coordinate analytic growth constant of Section 2.5.

```{=latex}
\begin{theorem}[Effective Exterior Scattering-Phase Upper Bound and Conditional Dirichlet Pólya Threshold]\label{thm:1}
```

Let $d \ge 2$, and let $\Omega \subset \mathbb{R}^d$ be a bounded open strictly convex domain with real-analytic boundary $\partial\Omega \in C^\omega$, strictly positive lower principal curvature $\kappa_{\min} > 0$, and explicit parameters $(|\Omega|, |\partial\Omega|, r_{\mathrm{in}}, R_{\max}, \kappa_{\min}, \kappa_{\max}, M_1, M_2, \rho, M_h)$. Then the following bounds hold with fully expanded, zero-compactness constants in those parameters.

1. (Piece A: Unconditional Effective Exterior Scattering-Phase Upper Bound.) For every $k \ge 10 K_1(\Omega)$,
   $$s_{\mathrm{ext}}^D(\Omega, k^2) \;\le\; W_d(\Omega, k^2) + B_d(\Omega, k^2) + C_{\mathrm{init}}(\Omega) + C_A(\Omega)\, k^{d-2}\big(\log(k R_{\max})\big)^{\mathbf{1}_{d=2}} + C_{\mathrm{exp}}(\Omega),$$
   with effective constants $C_{\mathrm{init}}(\Omega)$, $C_A(\Omega)$, and $C_{\mathrm{exp}}(\Omega)$ constructed unconditionally in Section 2.7. In particular, for every $k \ge K_{A,\mathrm{dom}}(\Omega) := \max(10 K_1(\Omega), K_{\mathrm{init+exp}}(\Omega), K_{\mathrm{A,err}}(\Omega))$,
   $$s_{\mathrm{ext}}^D(\Omega, k^2) \;\le\; W_d(\Omega, k^2) + \left(1 + \frac{1}{75}\right) B_d(\Omega, k^2).$$
2. (Piece B: Conditional Effective Positive-Operator Lower Bound under Hypothesis (H-GB).) Assume Hypothesis (H-GB) of Section 3.3 with explicit constants $K_B(\Omega, \delta)$ and $C_{\mathrm{GB}}(\Omega, \delta)$ at $\delta \in (0, 1/8]$. Then for every $k \ge K_B(\Omega, \delta)$,
   $$\mathrm{Tr}\!\big(Q_2^+(k)\big) \;\ge\; \frac{119}{100}\,\big(1 - c_1^{\mathrm{geom}}(\Omega)\,\delta\big)\, B_d(\Omega, k^2) - C_B(\Omega, \delta)\, k^{d - 3/2},$$
   with $c_1^{\mathrm{geom}}(\Omega) = (d+7)/4$ and $C_B(\Omega, \delta) = 9\, C_{\mathrm{GB}}(\Omega, \delta)\, R_{\max}^{-1/2}\, b_d\, |\partial\Omega|$.
3. (Combined Effective Dirichlet Pólya Inequality under Hypothesis (H-GB).) Assume Hypothesis (H-GB) at $\delta_* := \min\!\big(1/8,\, 12/(119\, c_1^{\mathrm{geom}}(\Omega))\big)$, and set $K_0(\Omega) := \max(K_{A,\mathrm{dom}}(\Omega), K_B(\Omega, \delta_*), K_{\mathrm{B,err}}(\Omega))$ as in Section 4. Then for every $k \ge K_0(\Omega)$,
   $$N_D(\Omega, k^2) \;\le\; s_{\mathrm{ext}}^D(\Omega, k^2) - \mathrm{Tr}\!\big(Q_2^+(k)\big) \;\le\; W_d(\Omega, k^2) - \frac{1}{20}\, B_d(\Omega, k^2) \;<\; W_d(\Omega, k^2).$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-1
label: PROVED
-->

Four scope and transparency remarks clarify what Theorem 1 proves unconditionally and what remains conditional on Hypothesis (H-GB).

**Remark 1 (Real-analytic scope, positive curvature, and the Gevrey $s = 3/2$ barrier).** Theorem 1 requires both real-analytic boundary regularity ($\partial\Omega \in C^\omega$) and uniform positive lower principal curvature $\kappa_{\min} > 0$ (strict convexity alone permits flat points where $\kappa_{\min} = 0$). On the interpolation wedge $W_k^{\mathrm{interp}}$ of Section 2.6, the harmonic measure of the elliptic top edge scales as $\omega_{\mathrm{top}} \asymp k^{-2/3}$. For a boundary of Gevrey class $G^s$, optimal truncation in the elliptic regime gives an exponential remainder $\exp(-c k^{1/s})$, which Two-Constants interpolation transforms into $\exp(-c' k^{1/s - 2/3})$. Decay therefore persists for $1 \le s < 3/2$ and vanishes at the critical index $s = 3/2$. Obtaining an effective $K_0(\Omega)$ for general $C^\infty$ strictly convex bodies lies outside this mechanism and remains open.

**Remark 2 (Unconditional Piece A thresholds vs conditional Piece B assembly).** Every constant entering the unconditional Piece A dominance threshold $K_{A,\mathrm{dom}}(\Omega) = \max(10 K_1(\Omega), K_{\mathrm{init+exp}}(\Omega), K_{\mathrm{A,err}}(\Omega))$ is explicitly expanded in closed form in terms of $d$ and the ten domain parameters, with zero unexpanded placeholders. Self-certifying all ten geometric parameters and evaluating $K_{A,\mathrm{dom}}(\Omega)$ in outward-rounded IEEE-754 interval arithmetic across six 2D and 3D real-analytic benchmark bodies in Tables 2 and 3 yields certified unconditional Piece A thresholds $\log_{10} K_{A,\mathrm{dom}}(\Omega) \approx 101.88$ to $162.23$, governed by the stretched-exponential tail $C_{\mathrm{exp}}(\Omega) \propto \Gamma(3d + 2m)\, c_{\mathrm{net}}(\Omega)^{-(3d + 2m)}$. Parts 2 and 3 of Theorem 1 remain conditional on Hypothesis (H-GB) (Section 3.3), because the non-effective or incomplete steps in the earlier v1.0.1 Gaussian-beam remainder argument (specifically, global $O(t^{-M})$ transverse decay vs the true $t^{-(d-1)/2}$ stationary-phase rate along interior incident-cap directions, weighted $L^2$ spatial-moment bounds for the phase-unfreezing boundary residual, and rigorous centered-spread overlap estimates for the corrected outgoing packet $f(\omega) = e^{-ik y_-\cdot\omega}\omega_d \chi_{\mathrm{freq}} a_{\mathrm{ref}}$) are not closed unconditionally here. In dimension $d = 2$, simply connected domains are already settled for all frequencies by Tang and Wang [TW26a], and Euclidean balls in all dimensions are settled for all frequencies by Filonov, Levitin, Polterovich, and Sher [FLPS23].

**Remark 3 (Imported inside-outside duality).** The exact Dirichlet inside-outside spectral duality identity
$$N_D(\Omega, k^2) = s_{\mathrm{ext}}^D(\Omega, k^2) - \sum_{j=1}^\infty \left\{\frac{-\theta_j(k)}{2\pi}\right\} \qquad (k^2 \notin \sigma(-\Delta_\Omega^D)),$$
where $\{e^{i\theta_j(k)}\}_{j \ge 1}$ are the eigenvalues of the exterior Dirichlet scattering matrix $S(k)$, is imported from [Per26e, Theorem 2.1] (valid for all smooth bounded domains with connected exterior in every dimension $d \ge 2$, proved via $\delta$-shell homotopy and the Birman-Krein invariance principle; summarized in Section 3.1). Every other step of Piece A (Section 2), Piece B (Section 3, including the positive minorant $P_2^+$ of [Per26f]), and the assembly of $K_0(\Omega)$ (Section 4) is proved self-containedly in this paper.

**Remark 4 (Formalization and computational trust boundary).** The companion standalone zero-Mathlib Lean 4 library PolyaEffectiveK0 (44 audited headline declarations out of 106 proved library theorems, zero sorry, zero native_decide, kernel check passed) formalizes strictly the algebraic, combinatorial, rational-arithmetic, and five-component maximum threshold assembly over an abstract ordered field (with constructive non-vacuity witnesses on the exact rational model `ExactRat`), culminating in the conditional master theorems parameterized by the explicit PDE hypothesis records; transcendental bounds such as $\pi$, $\sqrt{2}$, and $e$ enter Lean as exact integer-surrogate inequalities verified independently from Taylor enclosures in the Python and C99 certifiers. All unconditional Piece A complex-scaling, Fermi-coordinate, Schatten-class, and Two-Constants estimates and all unconditional Piece B minorant, Hankel, and Morawetz-Rellich estimates are proved analytically in Sections 2 and 3, while the Gaussian-beam scattering-matrix approximation enters conditionally through Hypothesis (H-GB). Independently, a zero-float exact-rational Python verifier certifies $P_2^+(x) \le \{x\}$ and all rational constant inequalities, and a standalone zero-`libm`, zero-FMA C99 interval certifier (`libc.so.6` only, byte-identical `-O0 == -O2 == UBSan`) certifies all algebraic gates together with self-certified geometric parameter enclosures and rigorous outward-rounded enclosures of all unconditional Piece A thresholds $\log_{10} K_{A,\mathrm{dom}}'(\Omega)$ on all six benchmark bodies. Separate `-lm` C99 Hankel-Morawetz and Python geometry scripts provide double-precision numerical corroboration (evidence only, not part of the proof). Exact script and declaration names are listed in Section 7.

# Piece A: Effective Exterior Scattering-Phase Upper Bound {#sec.piecea}

Throughout Section 2, fix $k \ge 10 K_1(\Omega)$ and distinguish three explicit subsets of the complex spectral $z$-plane:

- Full resonance-free wedge (Sections 2.2 to 2.4):
  $$W_k^{\mathrm{full}} := \left\{z = r e^{i\alpha} : r \in \left[\frac{k}{2},\, 2k\right],\; -\alpha_- \le \alpha \le \frac{\pi}{2}\right\}, \qquad \alpha_- := \frac{1}{2}\, c_*\, \kappa_{\min}^{2/3}\, k^{-2/3}.$$
- Elliptic top sector (Section 2.5):
  $$W_k^{\mathrm{top}} := \left\{z = r e^{i\alpha} : r \in \left[\frac{k}{2},\, 2k\right],\; \frac{3\pi}{8} \le \alpha \le \frac{\pi}{2}\right\},$$
  which lies inside the wider uniform elliptic domain
  $$\mathcal{E}_k := \left\{z \in \mathbb{C} : |z| \in \left[\frac{k}{2},\, 2k\right],\; \mathrm{Im}\, z > 0,\; \mathrm{Re}(-z^2) \ge \frac{1}{6} k^2\right\}.$$
- Interpolation wedge (Section 2.6 Two-Constants theorem):
  $$W_k^{\mathrm{interp}} := \left\{z = r e^{i\alpha} : r \in \left[\frac{k}{2},\, 2k\right],\; -\alpha_- \le \alpha \le \frac{3\pi}{8}\right\}.$$

Figure 1 displays these three spectral regions, the Cauchy disk $\mathcal{D}_k$ around $z = ik$, the reality-normalization arc starting at $\tau_0 = -k^2$, and the resulting Two-Constants decay exponent $1/s - 2/3$ as a function of the boundary Gevrey regularity index $s$.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig1_wedge_two_constants.pdf}
\caption{Geometry of Piece A in the spectral $z$-plane and the regularity barrier. (a) For fixed $k \ge 10 K_1(\Omega)$, the full wedge $W_k^{\mathrm{full}}$ splits into the elliptic top sector $W_k^{\mathrm{top}}$ (teal) and the interpolation wedge $W_k^{\mathrm{interp}}$ (blue and amber) reaching angle $-\alpha_- = -\frac{1}{2} c_* \kappa_{\min}^{2/3} k^{-2/3}$ below the positive real axis, strictly above the rotated essential spectrum ray $e^{-i\pi/8}\mathbb{R}_+$ (red dotted); the Cauchy disk $\mathcal{D}_k$ (dashed) around $ik$ and the reality-normalization arc from $\tau_0 = -k^2$ to $k^2 + i0$ (red solid) lie inside $W_k^{\mathrm{full}}$. (b) Under Nevanlinna's Two-Constants theorem with harmonic measure $\omega_{\mathrm{top}} \asymp k^{-2/3}$, a Gevrey-$s$ elliptic remainder $\exp(-c k^{1/s})$ produces net decay $\exp(-c_{\mathrm{net}} k^{1/s - 2/3})$, yielding $k^{1/3}$ stretched-exponential decay for real-analytic boundaries ($s = 1$) and vanishing at the critical index $s = 3/2$.}
\end{figure}

In the seven subsections below we establish each link of Piece A in order: globally blended normal-coordinate complex scaling, the elementary cubic resonance-free resolvent bound, Lie-ball Stokes trace continuation, the polynomial trace bound on $W_k^{\mathrm{full}}$, fixed-$k$ Schatten $\mathfrak{S}_m$ Combes-Thomas telescoping on $\mathcal{E}_k$, Two-Constants interpolation with reality normalization at $\tau_0 = -k^2$, and Rellich-Wigner-Smith monotonicity with the heat-trace initial bound.

## Link A: Globally Blended Normal-Coordinate Complex Scaling {#sec.linka}

Because $\Omega$ is bounded and strictly convex, the exterior normal collar map $\Phi : \partial\Omega \times [0, \infty) \to \overline{\Omega^c}$, $\Phi(y, r) = y + r\hat\nu(y)$, is a global $C^\omega$ diffeomorphism with strictly positive Jacobian $J_0(y, r) = \prod_{j=1}^{d-1}(1 + r\kappa_j(y))$, closest-point projection $\pi(x) = y$, and distance $s(x) = r = \mathrm{dist}(x, \partial\Omega)$. Multiplication by $J_0^{1/2}$ defines the real unitary isometry
$$U_0 : L^2(\Omega^c, dx) \xrightarrow{\;\sim\;} L^2(\partial\Omega \times \mathbb{R}_+, d\sigma(y)\, dr), \qquad (U_0 f)(y, r) = J_0(y, r)^{1/2} f(\Phi(y, r)).$$
Fix $\theta := \pi/8$ (so $\sin(2\theta) = \cos(2\theta) = 1/\sqrt{2}$ and $\tan\theta = \sqrt{2} - 1 \approx 0.4142 < 1$) and $R_1 := 20\max(R_{\max}, \kappa_{\min}^{-1})$. Choose a fixed smooth monotone cutoff $\psi \in C^\infty([0, \infty), [0, 1])$ with $\psi \equiv 1$ on $[0, R_1]$, $\psi \equiv 0$ on $[2 R_1, \infty)$, $|\psi'(r)| \le 2/R_1$ (achievable since $\int_{R_1}^{2R_1} |\psi'| = 1$; for instance, a $C^\infty$ mollification of the quintic Hermite ramp with maximum slope $15/(8 R_1)$), and $|\psi^{(j)}(r)| \le (4/R_1)^j$ for $j = 2, 3$. Define the totally real embedding $X : \overline{\Omega^c} \to \mathbb{C}^d$ by
$$X(x) := e^{i\theta} x + \psi(s(x))\,(1 - e^{i\theta})\,\pi(x).$$
Direct differentiation establishes four global properties of $X$:

1. *Near the boundary ($0 \le r \le R_1$):* $X(y + r\hat\nu(y)) = y + e^{i\theta} r \hat\nu(y)$, fixing $\partial\Omega$ pointwise.
2. *Far field ($r \ge 2 R_1$):* $X(x) = e^{i\theta} x$, exact Euclidean rotation.
3. *Transition zone ($R_1 \le r \le 2 R_1$):* Since $D_x \pi(x) = (I + r W_y)^{-1} P_{T_y\partial\Omega}$ has operator norm at most $(1 + r\kappa_{\min})^{-1} \le (R_1 \kappa_{\min})^{-1}$ and $|\pi(x)| \le R_{\max}$, writing $D_x X(x) = e^{i\theta}(I + \Delta(x))$ gives
   $$\|\Delta(x)\|_{\mathrm{op}} = \|D_x X(x) - e^{i\theta} I\|_{\mathrm{op}} \;\le\; |1 - e^{i\theta}|\left(|\psi'(r)| R_{\max} + \frac{1}{R_1 \kappa_{\min}}\right) \;\le\; 2\sin\left(\frac{\pi}{16}\right)\left(\frac{2}{20} + \frac{1}{20}\right) \;<\; 0.059 \;<\; 0.06.$$
   Hence $G_\theta(x) := (D_x X(x))^T (D_x X(x)) = e^{2i\theta}(I + M(x))$ with $M := \Delta + \Delta^T + \Delta^T\Delta$ satisfying $\|M(x)\|_{\mathrm{op}} \le 2(0.06) + 0.06^2 = 0.1236 < 1$. By the Neumann series $(I + M)^{-1} = I + \sum_{n=1}^\infty (-M)^n$, we obtain $G_\theta(x)^{-1} = e^{-2i\theta} I + E(x)$ with $\|E(x)\|_{\mathrm{op}} \le 0.1236/(1 - 0.1236) < 0.142 < 0.2357 = \frac{1}{3}\sin(2\theta)$ on $[R_1, 2 R_1]$ and $E(x) \equiv 0$ for $r \ge 2 R_1$.
4. *Global Lie-ball containment:* Write $X(x) = x_{\mathrm{re}} + i x_{\mathrm{im}}$. On $0 \le r \le R_1$, we have $x_{\mathrm{re}} = y + (r\cos\theta)\hat\nu(y)$, so $\mathrm{dist}(x_{\mathrm{re}}, \partial\Omega) = r\cos\theta$ and $|x_{\mathrm{im}}| = r\sin\theta = \tan(\theta)\,\mathrm{dist}(x_{\mathrm{re}}, \partial\Omega) \approx 0.4142\,\mathrm{dist}(x_{\mathrm{re}}, \partial\Omega)$. On $r \ge R_1$, $|x_{\mathrm{im}}| = \sin\theta\, |x - \psi(r)\pi(x)| \le \sin\theta\,(r + R_{\max}) \le 1.05\, r\sin\theta$, while $\mathrm{dist}(x_{\mathrm{re}}, \partial\Omega) \ge r\cos\theta - (1 - \cos\theta) R_{\max} \ge 0.99\, r\cos\theta$, so globally on $\Omega^c$,
   $$\frac{|x_{\mathrm{im}}|}{\mathrm{dist}(x_{\mathrm{re}}, \partial\Omega)} \;\le\; 1.07 \tan\left(\frac{\pi}{8}\right) \;\le\; 0.45 \;<\; 1$$
   (on the concrete test bodies of Section 5, direct sampling gives maxima $0.4200$ on the 2D ellipse $(1, 0.5)$ and $0.4209$ on the 3D triaxial ellipsoid $(1, 0.8, 0.6)$, both strictly below the analytic bound $0.45$). Hence the contour $\Gamma_\theta := X(\Omega^c)$ lies strictly inside the union of open Lie balls $\bigcup_{x_{\mathrm{re}} \in \Omega^c} L(x_{\mathrm{re}}, \mathrm{dist}(x_{\mathrm{re}}, \partial\Omega))$.

Pulling back $-\Delta_{\mathbb{C}^d}$ along $X$ via the Piola identity $\partial_\alpha(\mathrm{cof}(D_x X)_{k\alpha}) = 0$ yields $-\Delta_{G_\theta} u = -(\det G_\theta)^{-1/2} \partial_\alpha((\det G_\theta)^{1/2} G_\theta^{\alpha\beta}\partial_\beta u)$. Conjugating on the single global Hilbert space $L^2(\Omega^c, dx)$ by $\phi(x) := (\det D_x X(x))^{1/2}$ (principal branch near $e^{id\theta/2}$) cancels all first-order terms identically by symmetry of $A = G_\theta^{-1}$:
$$-\phi^{-1}\mathrm{div}_x\!\big(\phi^2 A \nabla_x(\phi^{-1} v)\big) = -\mathrm{div}_x(A\nabla_x v) + \frac{\mathrm{div}_x(A\nabla_x\phi)}{\phi}\, v.$$
This defines the closed sectorial operator $P_\theta$ on $L^2(\Omega^c, dx)$ with domain $H^2(\Omega^c) \cap H^1_0(\Omega^c)$:
$$P_\theta v := -\mathrm{div}_x\!\big(G_\theta(x)^{-1}\nabla_x v\big) + V_\theta(x) v, \qquad V_\theta(x) := \frac{\mathrm{div}_x(G_\theta(x)^{-1}\nabla_x\phi(x))}{\phi(x)}.$$
Because $X(x) = e^{i\theta} x$ on $\{r \ge 2 R_1\}$, both $E \equiv 0$ and $V_\theta \equiv 0$ on $\{r \ge 2 R_1\}$. On $\{0 \le r \le R_1\}$, under the real unitary isometry $U_0$, setting $\mathcal{J}_\theta(y, r) := J_0(y, r)\det(D_x X) = e^{i\theta}\prod_{j=1}^{d-1}(1 + e^{i\theta} r\kappa_j(y))$, conjugating $-\Delta_{G_\theta}$ by $\mathcal{J}_\theta^{1/2}$ on $L^2(\partial\Omega \times [0, R_1], d\sigma\, dr)$ is unitarily identical to $U_0 P_\theta U_0^*$ and acts explicitly as
$$(U_0 P_\theta U_0^* \tilde v)(y, r) = -e^{-2i\theta}\partial_r^2 \tilde v - \mathrm{div}_{g_0}\!\big((I + e^{i\theta} r W_y)^{-2}\nabla_{g_0} \tilde v\big) + \tilde V_\theta(y, r)\tilde v,$$
where $L := \frac{1}{2}\log\mathcal{J}_\theta$ satisfies $|\partial_r L| \le \frac{d-1}{2}\kappa_{\max}$, $|\partial_r^2 L| \le \frac{d-1}{2}\kappa_{\max}^2$, and (with $B := (I + e^{i\theta} r W_y)^{-1}$, $\|B\|_{\mathrm{op}} \le 1$, $\|r B\|_{\mathrm{op}} \le (\kappa_{\min}\cos\theta)^{-1} < 11/(10\kappa_{\min})$) $\|\nabla_{g_0} L\| \le \frac{11}{20}(d-1)^{3/2} M_1/\kappa_{\min}$ and $|\nabla_{e_a}\nabla_{e_b} L| \le \frac{d-1}{2}(\frac{11}{10} M_2/\kappa_{\min} + \frac{121}{100} M_1^2/\kappa_{\min}^2)$, giving $|\tilde V_\theta| \le d^2 \kappa_{\max}^2 + 4 d^3 M_1^2/\kappa_{\min}^2 + d^3 M_2/\kappa_{\min}$ on $\{0 \le r \le R_1\}$. On the transition zone $\{R_1 \le r \le 2 R_1\}$, differentiating $\Delta = (e^{-i\theta} - 1)(\psi'(s)\pi\otimes\hat\nu + \psi(s) A_r)$ (with $\|A_r\| \le 1/20$, $\|W_y A_r\| \le 1/R_1$, $|\psi^{(j)}| \le (4/R_1)^j$ for $j = 2, 3$) yields $\|D\Delta\| \le R_1^{-1} + M_1/(1000\kappa_{\min})$ and $\|D^2\Delta\| \le 6 R_1^{-2} + M_1/(40 R_1\kappa_{\min}) + M_1^2/(200\kappa_{\min}^2) + M_2/(1000\kappa_{\min})$. Combining both regions with a factor-of-$2$ safety margin gives the explicit global bound (writing $\|V_\theta\|_\infty := \max(\|V_\theta\|_{L^\infty}, \|\tilde V_\theta\|_{L^\infty})$)
$$\|V_\theta\|_\infty \;\le\; C_V(\Omega) := 16 d^3\left(\kappa_{\max}^2 + \frac{M_1^2}{\kappa_{\min}^2} + \frac{M_2}{\kappa_{\min}} + \frac{4}{R_1^2}\right).$$

## Link B: Elementary Cubic Resonance-Free Region and Resolvent Bound {#sec.linkb}

Classical cubic resonance-free regions for strictly convex obstacles go back to Melrose, Sjöstrand, and Zworski [MS78, SjZ91] via microlocal parametrices and non-effective constants. On the globally blended normal-coordinate operator $P_\theta$ of Section 2.1, a ten-line energy-Poincaré argument gives an explicit cubic region and a sharp, fully explicit resolvent constant $C_* = 200$.

```{=latex}
\begin{lemma}[Cubic Resonance-Free Region and Sharp Scaled Resolvent Bound]\label{lem:1}
```

For every $k \ge 10 K_1(\Omega)$ and every $z = r e^{i\alpha} \in W_k^{\mathrm{full}}$, the operator $P_\theta - z^2$ is invertible on $L^2(\Omega^c)$ and satisfies
$$\big\|(P_\theta - z^2)^{-1}\big\|_{L^2(\Omega^c) \to L^2(\Omega^c)} \;\le\; \frac{C_*}{\kappa_{\min}^{2/3}\, r^{4/3}}, \qquad C_* = 200.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-1
label: PROVED
-->

*Proof of Lemma 1.* Let $(P_\theta - z^2) v = f$ with $v \in H^2(\Omega^c) \cap H^1_0(\Omega^c)$. Because $W_y$ is real symmetric, its principal directions $\{e_j\}$ form a real orthonormal basis of $T_y \partial\Omega$ at each $y$, so on $\{0 \le r \le R_1\}$,
$$\big\langle (I + e^{i\theta} r W_y)^{-2}\nabla_{g_0}\tilde v,\, \nabla_{g_0}\tilde v \big\rangle_{g_0} = \sum_{j=1}^{d-1} \frac{|\nabla_{e_j}\tilde v|^2}{(1 + e^{i\theta} r\kappa_j(y))^2}.$$
For $\theta = \pi/8$ and any $x = r\kappa_j \ge 0$, direct computation gives $\mathrm{Re}((1 + e^{i\theta} x)^{-2}) > 0$ and $-\mathrm{Im}((1 + e^{i\theta} x)^{-2}) \ge 0$. Moreover, since $\cos(2\theta) = \cos^2\theta - \sin^2\theta < \cos^2\theta$, we have $1 + 2 x\cos\theta + x^2\cos(2\theta) < (1 + x\cos\theta)^2$, so for every $x \ge x_0$ with $x_0 \in (0, 1]$,
$$\frac{-\mathrm{Im}((1 + e^{i\theta} x)^{-2})}{\mathrm{Re}((1 + e^{i\theta} x)^{-2})} = \frac{2 x\sin\theta(1 + x\cos\theta)}{1 + 2 x\cos\theta + x^2\cos(2\theta)} \;>\; \frac{2 x\sin\theta}{1 + x\cos\theta} \;\ge\; \frac{2 x_0\sin\theta}{1 + \cos\theta} \;>\; \frac{\sin\theta}{2}\, x_0 = c_1 x_0.$$
On $\{r \ge R_1\}$, the transition bound $\|E(x)\|_{\mathrm{op}} \le \frac{1}{3}\sin(2\theta)$ gives $-\mathrm{Im}\langle G_\theta^{-1}\nabla v, \nabla v\rangle \ge \frac{1}{2}\mathrm{Re}\langle G_\theta^{-1}\nabla v, \nabla v\rangle \ge c_1 x_0 \mathrm{Re}\langle G_\theta^{-1}\nabla v, \nabla v\rangle$ automatically. We split $W_k^{\mathrm{full}}$ into three angular regions.

*Region 1 ($\alpha \in [-\alpha_-, \pi/8]$).* Write $z = \kappa_r - i\gamma$ with $\kappa_r = r\cos\alpha$ and $\gamma = -r\sin\alpha$. Since $r \in [k/2, 2k]$ and $\cos\alpha \ge \cos(\pi/8) > 0.9238$, we have $\kappa_r \ge 4.6 K_1(\Omega) > K_1(\Omega)$. Whenever $\gamma > 0$ (that is, $\alpha \in [-\alpha_-, 0)$),
$$\gamma = r\sin|\alpha| \le r\alpha_- = \frac{1}{2}\left(\frac{r}{k}\right)^{2/3} c_* \kappa_{\min}^{2/3} r^{1/3} \le \frac{2^{2/3}}{2\cos^{1/3}(\alpha)} c_* \kappa_{\min}^{2/3} \kappa_r^{1/3} < c_* \kappa_{\min}^{2/3} \kappa_r^{1/3}.$$
Set $\delta := c_\delta \kappa_{\min}^{-1/3} \kappa_r^{-2/3}$ ($c_\delta = 4$). Because $\kappa_r \ge 100\kappa_{\max} \ge 100\kappa_{\min}$, we have $2\delta = 8\kappa_{\min}^{-1/3}\kappa_r^{-2/3} \le 8 \cdot 100^{-2/3}\kappa_{\min}^{-1} < 0.38\,\kappa_{\min}^{-1} < \min(\kappa_{\min}^{-1}, R_1/2)$, so $x_0 := \delta\kappa_{\min} \in (0, 1/2]$. Let $E_r := \int_{\partial\Omega}\int_0^{R_1} |\partial_r \tilde v|^2\, dr\, d\sigma$ and $\gamma_+ := \max(\gamma, 0)$.

1. *Global imaginary-part estimate:* Taking $-\mathrm{Im}\langle (P_\theta - z^2) v, v\rangle = -\mathrm{Im}\langle f, v\rangle$ (with $-\mathrm{Im}(-z^2) = -2\kappa_r \gamma$, favorable when $\gamma \le 0$) yields
   $$\sin(2\theta)\, E_r \;\le\; \big(2\kappa_r \gamma_+ + \|V_\theta\|_\infty\big)\|v\|^2 + \|f\|\,\|v\|.$$
2. *Near-boundary Poincaré estimate ($0 \le r \le 2\delta$):* Because $\tilde v(y, 0) = 0$, the sharp one-dimensional Dirichlet-Neumann Poincaré inequality on $[0, 2\delta]$ gives
   $$\|v\|_{L^2(r \le 2\delta)}^2 \;\le\; \frac{16\delta^2}{\pi^2}\, E_r.$$
3. *Away-from-boundary sectorial estimate ($r \ge \delta$):* Fix $\chi_\delta \in C^\infty([0, \infty), [0, 1])$ with $\chi_\delta \equiv 0$ on $[0, \delta]$, $\chi_\delta \equiv 1$ on $[2\delta, \infty)$, $|\chi_\delta'| \le 2/\delta$, and $|\chi_\delta''| \le 8/\delta^2$, and set $w := \chi_\delta(r) v$. Because $\chi_\delta$ depends only on $r$ and $\mathrm{supp}(\chi_\delta') \subset [\delta, 2\delta] \subset (0, R_1/2)$, the commutator is purely normal: $[P_\theta, \chi_\delta] v = -e^{-2i\theta}(2\chi_\delta'\partial_r \tilde v + \chi_\delta'' \tilde v)$ in $U_0$-coordinates. By Cauchy-Schwarz and Step 2,
   $$\big|\langle [P_\theta, \chi_\delta] v, w\rangle\big| \;\le\; \frac{4}{\delta} E_r^{1/2}\|v\|_{r \le 2\delta} + \frac{8}{\delta^2}\|v\|_{r \le 2\delta}^2 \;\le\; \left(\frac{16}{\pi} + \frac{128}{\pi^2}\right) E_r \;\le\; 19\, E_r.$$
   On $\mathrm{supp}(w) \subset \{r \ge \delta\}$, every second-order term satisfies $-\mathrm{Im} - c_1 \delta\kappa_{\min}\mathrm{Re} \ge 0$. Applying $(-\mathrm{Im} - c_1 \delta\kappa_{\min}\mathrm{Re})$ to $\langle (P_\theta - z^2) w, w\rangle = \langle \chi_\delta f, w\rangle + \langle [P_\theta, \chi_\delta] v, w\rangle$ (using $1 + c_1 \delta\kappa_{\min} < 2$) yields
   $$\alpha_{\mathrm{coer}}\, \|w\|^2 \;\le\; 2\,\|f\|\,\|v\| + 38\, E_r, \qquad \alpha_{\mathrm{coer}} := c_1 \delta\kappa_{\min}\mathrm{Re}(z^2) - 2\kappa_r \gamma_+ - 2\|V_\theta\|_\infty.$$
4. *Closure:* Adding Step 2 and Step 3 divided by $\alpha_{\mathrm{coer}}$ (with $\|v\|^2 \le \|v\|_{r \le 2\delta}^2 + \|w\|^2$) and substituting Step 1 gives, with $\beta_0 := 2\kappa_r\gamma_+ + \|V_\theta\|_\infty$,
   $$\|v\|^2 \;\le\; \frac{\beta_0}{\sin(2\theta)}\left(\frac{16\delta^2}{\pi^2} + \frac{38}{\alpha_{\mathrm{coer}}}\right)\|v\|^2 + \left[\frac{2}{\alpha_{\mathrm{coer}}} + \frac{1}{\sin(2\theta)}\left(\frac{16\delta^2}{\pi^2} + \frac{38}{\alpha_{\mathrm{coer}}}\right)\right]\|f\|\,\|v\|.$$

We check both subcases of Region 1 explicitly. In Subcase 1a ($\alpha \in [-\alpha_-, 0]$), we have $\|V_\theta\|_\infty \le \frac{1}{4} c_0 \kappa_{\min}^{2/3}\kappa_r^{4/3}$ and $2\kappa_r\gamma_+ \le \frac{1}{2} c_0 \kappa_{\min}^{2/3}\kappa_r^{4/3}$, so $\beta_0 < c_0 \kappa_{\min}^{2/3}\kappa_r^{4/3}$. Since $\mathrm{Re}(z^2) = \kappa_r^2 - \gamma^2 \ge (1 - c_*^2 \cdot 100^{-4/3})\kappa_r^2 \ge 0.9999\,\kappa_r^2$, we obtain $\alpha_{\mathrm{coer}} > 0.76\,\kappa_{\min}^{2/3}\kappa_r^{4/3}$. The coefficient of $\|v\|^2$ is bounded by $(0.003/0.7071)(256/\pi^2 + 38/0.76) < 0.323 < 1/3$. Absorbing $(1/3)\|v\|^2$ into the left-hand side (factor $3/2$) and using $\kappa_r^{-4/3} \le (\cos\alpha_-)^{-4/3} r^{-4/3} \le 1.001\, r^{-4/3}$ gives $\|v\| < 166\,\kappa_{\min}^{-2/3} r^{-4/3}\|f\| < 200\,\kappa_{\min}^{-2/3} r^{-4/3}\|f\|$. In Subcase 1b ($\alpha \in (0, \pi/8]$), $\gamma_+ = 0$ and $\beta_0 = \|V_\theta\|_\infty \le \frac{1}{4} c_0 \kappa_{\min}^{2/3}\kappa_r^{4/3}$, while $\mathrm{Re}(z^2) = r^2\cos(2\alpha) \ge (1/\sqrt{2})\kappa_r^2$, giving $\alpha_{\mathrm{coer}} > 0.539\,\kappa_{\min}^{2/3}\kappa_r^{4/3}$. The coefficient of $\|v\|^2$ is below $0.103 < 1/8$; absorbing $(1/8)\|v\|^2$ (factor $8/7$) and converting $\kappa_r^{-4/3} \le (\cos(\pi/8))^{-4/3} r^{-4/3} \le 1.112\, r^{-4/3}$ gives $\|v\| < 179\,\kappa_{\min}^{-2/3} r^{-4/3}\|f\| < 200\,\kappa_{\min}^{-2/3} r^{-4/3}\|f\|$.

*Region 2 ($\alpha \in [\pi/8, 3\pi/8]$).* Here $\mathrm{Im}(z^2) = r^2\sin(2\alpha) \ge (\sqrt{2}/2) r^2$. Since the second-order part of $P_\theta$ satisfies $\mathrm{Im}\langle -\mathrm{div}(G_\theta^{-1}\nabla v), v\rangle \le 0$ and $\|V_\theta\|_\infty \le \frac{1}{4} c_0 \kappa_{\min}^{2/3} K_1^{4/3} \le \frac{1}{4} r^2$ (as $r \ge 5 K_1$), we obtain $-\mathrm{Im}\langle (P_\theta - z^2) v, v\rangle \ge (\sqrt{2}/2 - 1/4) r^2 \|v\|^2 \ge 0.457\, r^2 \|v\|^2$, whence $\|(P_\theta - z^2)^{-1}\| \le 2.19/r^2 \le 200\,\kappa_{\min}^{-2/3} r^{-4/3}$.

*Region 3 ($\alpha \in [3\pi/8, \pi/2]$).* Here $\mathrm{Re}(-z^2) = -r^2\cos(2\alpha) \ge (\sqrt{2}/2) r^2$ and $\mathrm{Re}\langle P_\theta v, v\rangle \ge -\|V_\theta\|_\infty \|v\|^2 \ge -\frac{1}{4} r^2 \|v\|^2$, giving $\mathrm{Re}\langle (P_\theta - z^2) v, v\rangle \ge 0.457\, r^2 \|v\|^2$ and $\|(P_\theta - z^2)^{-1}\| \le 2.19/r^2 \le 200\,\kappa_{\min}^{-2/3} r^{-4/3}$.

Finally, at $r = 0$ the Dirichlet boundary condition satisfies the Lopatinskii covering condition for $P_\theta$ (the frozen normal symbol $e^{-2i\theta}\rho^2 + |\eta|^2 = 0$ has roots $\rho = \pm i e^{i\theta}|\eta|$ with $\mathrm{Im}\,\rho = \pm\cos\theta\,|\eta| \neq 0$), and on $\{r \ge 2 R_1\}$ we have $P_\theta = e^{-2i\theta}(-\Delta)$, whose essential spectrum $e^{-2i\theta}[0, \infty)$ is disjoint from $\{z^2 : z \in W_k^{\mathrm{full}}\}$. Therefore $P_\theta - z^2$ is Fredholm of index $0$ on the connected domain $\{\mathrm{Im}\, z > 0\} \cup W_k^{\mathrm{full}}$ and invertible at $z = i\mu$ for $\mu$ large; the a priori estimate proves invertibility throughout $W_k^{\mathrm{full}}$. $\square$

## Link C: Lie Balls and Exact Stokes Trace Continuation {#sec.linkc}

Let $P_{0, \theta}^{\mathrm{rot}} := e^{-2i\theta}(-\Delta_{\mathbb{R}^d})$ on $L^2(\mathbb{R}^d)$, and define the open Lie-ball neighborhood of $\Omega^c$ in $\mathbb{C}^d$,
$$\mathcal{U} := \Big\{X = x_{\mathrm{re}} + i x_{\mathrm{im}} \in \mathbb{C}^d : x_{\mathrm{re}} \in \Omega^c,\; |x_{\mathrm{im}}| < \mathrm{dist}(x_{\mathrm{re}}, \partial\Omega)\Big\}.$$
Because $z \in W_k^{\mathrm{top}}$ ($\arg z \in [3\pi/8, \pi/2]$) satisfies $\mathrm{Im}(z e^{it\theta}) \ge |z|\sin(3\pi/8) > 0$ for every $t \in [0, 1]$, the two-point resolvent kernel difference $D_m^{\mathrm{off}}(z; X, Y) := K_{\mathrm{ext}}^{(m)}(z; X, Y) - K_0^{(m)}(z; X, Y)$ (smooth across the diagonal $X = Y$ because the free singularity cancels identically and $m = \lfloor d/2 \rfloor + 1 > d/2$) solves the separate constant-coefficient elliptic equations $(\Delta_X + z^2)^m D_m^{\mathrm{off}} = 0$ and $(\Delta_Y + z^2)^m D_m^{\mathrm{off}} = 0$ on $\Omega^c \times \Omega^c$. By real-analytic elliptic regularity and Lie-ball continuation, $D_m^{\mathrm{off}}$ extends holomorphically to $\mathcal{U} \times \mathcal{U}$, so its diagonal restriction $D_m(z; X) := D_m^{\mathrm{off}}(z; X, X)$ is holomorphic throughout $\mathcal{U}$ and restricts on $\Gamma_\theta = X(\Omega^c) \subset \mathcal{U}$ to the diagonal kernel of $(P_\theta - z^2)^{-m} - (P_{0,\theta}^{\mathrm{rot}} - z^2)^{-m}$ (after removing the interior domain $\Omega$ on $e^{i\theta}\mathbb{R}^d$).

Consider the $(d + 1)$-chain $C_R := \{X_t(x) : t \in [0, 1],\; x \in \Omega^c \cap B_R\}$ defined by the homotopy $X_t(x) = e^{i t\theta} x + \psi(s(x))(1 - e^{i t\theta})\pi(x)$ (which satisfies $|(X_t)_{\mathrm{im}}|/\mathrm{dist}((X_t)_{\mathrm{re}}, \partial\Omega) \le 0.45 < 1$ for every $t \in [0, 1]$, hence $C_R \subset \mathcal{U}$ for $r > 0$). The holomorphic $d$-form $\beta := D_m(z; X)\, dX_1 \wedge \cdots \wedge dX_d$ is closed on $\mathcal{U}$ ($d\beta = 0$). Applying Stokes' theorem to $\beta$ on $C_R \cap \{r \ge \varepsilon\}$ and letting $\varepsilon \downarrow 0$ and $R \to \infty$: (i) the inner boundary at $r = \varepsilon$ vanishes as $\varepsilon \downarrow 0$ because $X_t(y) \equiv y$ is stationary on $\partial\Omega$ ($dX_t/\partial t = 0$ at $r = 0$) and $D_m$ is integrable up to $\partial\Omega$; and (ii) the outer boundary on $\{|x| = R, t \in [0, 1]\}$ (where $X_t(x) = e^{it\theta} x$) vanishes exponentially as $R \to \infty$ because $\mathrm{Im}(z e^{it\theta}) \ge |z|\sin(3\pi/8) > 0$ gives $|D_m(z; e^{it\theta} x)| \le C e^{-c |z| R}$ uniformly in $t \in [0, 1]$. For the free term on $B_R \setminus \Omega$, integrating the constant holomorphic $d$-form $K_0^{(m)}(z; 0, 0)\, dX_1 \wedge \cdots \wedge dX_d$ over the rotated interior $e^{i\theta}\Omega$ multiplies the volume by $e^{id\theta}$, giving $e^{id\theta}|\Omega| K_0^{(m)}(z; 0, 0)$; the side chain swept by $\partial\Omega$ cancels the exact excess $(e^{id\theta} - 1)|\Omega| K_0^{(m)}(z; 0, 0)$ identically against the exterior Jacobian difference $\int_{\Omega^c}(\det D_x X(x) - 1)\, dx = (e^{id\theta} - 1)|\Omega|$ (since $X(x) = e^{i\theta} x$ for $|x| \ge 2 R_1$ and $X|_{\partial\Omega} = \mathrm{id}$, so by Stokes' theorem on $B_R \setminus \Omega$, $\int_{B_R\setminus\Omega} \det D_x X\, dx = e^{id\theta}|B_R| - |\Omega| = |B_R\setminus\Omega| + (e^{id\theta} - 1)|B_R|$, leaving the constant free diagonal subtraction $-|\Omega| K_0^{(m)}(z; 0, 0)$ invariant). Thus, on $W_k^{\mathrm{top}}$,
$$F_m(z) := \mathrm{Tr}\!\Big((-\Delta_{\Omega^c}^D - z^2)^{-m} - (-\Delta_{\mathbb{R}^d} - z^2)^{-m}\Big) \;=\; \mathrm{Tr}\!\Big((P_\theta - z^2)^{-m} - (P_{0, \theta}^{\mathrm{rot}} - z^2)^{-m}\Big).$$
By Lemma 1 and the Identity Theorem, the right-hand side extends $F_m(z)$ holomorphically throughout $W_k^{\mathrm{full}}$.

## Link D: Explicit Polynomial Bound on $W_k^{\mathrm{full}}$ {#sec.linkd}

Choose smooth radial-distance cutoffs $\chi_1, \chi_1', \chi_0 \in C_c^\infty(\mathbb{R}^d, [0, 1])$ depending on $s(x)$ with strictly disjoint derivative supports: $\chi_1 \equiv 1$ on $\{r \le 2 R_1\}$ with $\mathrm{supp}\,\chi_1 \subset \{r < \frac{5}{2} R_1\}$; $\chi_1' \equiv 1$ on $\{r \le \frac{5}{2} R_1\}$ with $\mathrm{supp}\,\chi_1' \subset \{r < 3 R_1\}$; and $\chi_0 \equiv 1$ on $\{r \le \frac{16}{5} R_1\}$ with $\mathrm{supp}\,\chi_0 \subset \{r < \frac{7}{2} R_1\}$. Because $\Omega \subset B_{R_{\max}}$ with $R_{\max} \le \frac{1}{20} R_1$, the triangle inequality gives $\mathrm{supp}\,\chi_1 \subset B_{\frac{51}{20} R_1}$ and $\mathrm{supp}\,\chi_0 \subset B_{\frac{71}{20} R_1} \subset B_{4 R_1}$ in every dimension $d \ge 2$, while $0 \in \Omega$ implies $|x| \ge s(x) \ge \frac{16}{5} R_1$ on $\mathrm{supp}(1 - \chi_0)$. Write $R_\theta := (P_\theta - z^2)^{-1}$ and $R_0 := (P_{0, \theta}^{\mathrm{rot}} - z^2)^{-1}$, and split $F_m(z) = T_1 - T_2 + T_3$, where
$$T_1 := \mathrm{Tr}(\chi_0 R_\theta^m), \qquad T_2 := \mathrm{Tr}(\chi_0 R_0^m), \qquad T_3 := \mathrm{Tr}\!\big((1 - \chi_0)(R_\theta^m - R_0^m)\big).$$
We bound the three traces explicitly using Kato-Seiler-Simon estimates [Sim05] and Lemma 1.

```{=latex}
\begin{lemma}[Explicit Polynomial Trace Bound on $W_k^{\mathrm{full}}$]\label{lem:2}
```

For every $k \ge 10 K_1(\Omega)$ and every $z \in W_k^{\mathrm{full}}$,
$$\big|F_m(z)\big| \;\le\; C_-(\Omega)\, k^{d - 2m + \frac{2}{3} m}, \qquad C_-(\Omega) := 4 m\,\omega_d\,(4 R_1)^d\, (40336)^m\, \kappa_{\min}^{-2m/3}.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-2
label: PROVED
-->

*Proof of Lemma 2.* First note the uniform Kato-Seiler-Simon constant for $m = \lfloor d/2 \rfloor + 1 > d/2$ and any $a > 0$: since $m - d/2 \in \{1/2, 1\}$ has $\Gamma(m - d/2) \le \sqrt{\pi} < 2$,
$$\left(\int_{\mathbb{R}^d} \frac{d\xi}{(|\xi|^2 + a^2)^m}\right)^{\frac{1}{2m}} = \left(\pi^{d/2}\frac{\Gamma(m - d/2)}{\Gamma(m)}\right)^{\frac{1}{2m}} a^{\frac{d}{2m} - 1}, \qquad (2\pi)^{-\frac{d}{2m}}\left(\pi^{d/2}\frac{\Gamma(m - d/2)}{\Gamma(m)}\right)^{\frac{1}{2m}} \le 1.$$
By Dirichlet form bracketing $0 \le A := (-\Delta_{\Omega^c}^D + a^2)^{-1} \oplus 0_\Omega \le (-\Delta_{\mathbb{R}^d} + a^2)^{-1} =: B$ on $L^2(\mathbb{R}^d)$, the min-max principle gives $s_n(g A^{1/2}) \le s_n(g B^{1/2})$ for every $n \ge 1$ and every $g \in L^{2m}(\mathbb{R}^d)$, whence $\|g A^{1/2}\|_{\mathfrak{S}_{2m}} \le \|g\|_{L^{2m}(\mathbb{R}^d)}\, a^{d/(2m) - 1}$ in every dimension $d \ge 2$ (even or odd $m$).

For $T_1$, write $\chi_0 R_\theta^m = \chi_0 (P_\theta + k^2)^{-m}(I + (z^2 + k^2) R_\theta)^m$. Since $\cos\theta > \cos(2\theta) = 1/\sqrt{2}$, on $\{0 \le r \le R_1\}$ we have $\mathrm{Re}((1 + e^{i\theta} x)^{-2}) \ge (1/\sqrt{2})(1 + x)^{-2}$ for all $x \ge 0$, while on $\{r \ge R_1\}$ the bound $\|E\| \le 0.142$ gives $\mathrm{Re}(G_\theta^{-1}) \ge \frac{1}{2} I$. Together with $\|V_\theta\|_\infty \le \frac{1}{4} k^2$, this gives $\mathrm{Re}\langle (P_\theta + k^2) v, v\rangle \ge \frac{1}{2}(\|\nabla v\|^2 + k^2\|v\|^2)$. Set $w_0(x) := \frac{k}{8}\mathrm{dist}(x, B_{4 R_1})$ (Lipschitz constant $k/8$, identically $0$ on $\mathrm{supp}\,\chi_0 \subset B_{4 R_1}$) and $g(x) := e^{-w_0(x)/(2m)}$. For any $\gamma \in [0, 1]$, $|\nabla(\gamma w_0)| \le k/8$ perturbs the form by at most $\frac{1}{4}(\|\nabla v\|^2 + k^2\|v\|^2)$, so $e^{-\gamma w_0}(P_\theta + k^2)^{-1} e^{\gamma w_0} = A_k^{1/2} \widetilde T_\gamma A_k^{1/2}$ with $\|\widetilde T_\gamma\|_{\mathrm{op}} \le 4$ ($A_k := (-\Delta_{\Omega^c}^D + k^2)^{-1}$). Setting $\gamma_j := (2m - 2j + 1)/(2m) \in (0, 1)$ gives the exact telescoping factorization (since $\chi_0 e^{-w_0} = \chi_0$)
$$\chi_0 (P_\theta + k^2)^{-m} \;=\; \chi_0 \prod_{j=1}^{m} \Big(\big(g A_k^{1/2}\big)\, \widetilde T_{\gamma_j}\, \big(A_k^{1/2} g\big)\Big).$$
By Hölder's Schatten inequality, $\|\chi_0(P_\theta + k^2)^{-m}\|_{\mathfrak{S}_1} \le 4^m \|g\|_{L^{2m}}^{2m} k^{d - 2m}$. Using $(4 R_1 + s)^{d-1} \le (4 R_1)^{d-1} e^{(d-1)s/(4 R_1)}$ and $k R_1 \ge 3200 d$ (so $(d-1)/(4 R_1) < k/16$), we get $\|g\|_{L^{2m}}^{2m} = \int e^{-w_0} dx \le 2\omega_d (4 R_1)^d$. By Lemma 1 and $2^{4/3} < 2.52$, $|z^2 + k^2|\|R_\theta\| \le 5 k^2 \cdot 200 \cdot 2.52 \kappa_{\min}^{-2/3} k^{-4/3} = 2520\kappa_{\min}^{-2/3} k^{2/3}$, giving $1 + |z^2 + k^2|\|R_\theta\| \le 2521\kappa_{\min}^{-2/3} k^{2/3}$ and $|T_1| \le 2\omega_d(4 R_1)^d (10084)^m \kappa_{\min}^{-2m/3} k^{d - 2m + 2m/3}$.

For $T_2$, write $z = r e^{i\alpha} \in W_k^{\mathrm{full}}$ with $r \in [k/2, 2k]$ and $\alpha \in [-\alpha_-, \pi/2]$ (where $\alpha_- < 10^{-4}$ for $k \ge 10 K_1$). Setting $\phi := 2\alpha + 2\theta = 2\alpha + \pi/4 \in [\pi/4 - 2\alpha_-, 5\pi/4]$, the exact polar identity $|u - v e^{i\phi}|^2 = (u + v)^2\sin^2(\phi/2) + (u - v)^2\cos^2(\phi/2)$ with $u = |\xi|^2$ and $v = r^2$ gives
$$\big|e^{-2i\theta}|\xi|^2 - z^2\big| \;\ge\; \sin\!\left(\frac{\phi}{2}\right)\big(|\xi|^2 + r^2\big) \;\ge\; \sin\!\left(\frac{\pi}{8} - 10^{-4}\right)\!\left(|\xi|^2 + \frac{k^2}{4}\right) \;>\; \frac{3}{8}\left(|\xi|^2 + \frac{k^2}{4}\right)$$
uniformly on $W_k^{\mathrm{full}}$ (since $\sin(\pi/8 - 10^{-4}) > 0.38258 > 3/8$). For any Lipschitz weight $\Phi$ with $|\nabla\Phi| \le k/32$, the shifted free symbol $e^{-2i\theta}(\xi + i\nabla\Phi)^2 - z^2$ differs from $e^{-2i\theta}|\xi|^2 - z^2$ by at most $2|\xi|(k/32) + k^2/1024 \le \frac{1}{8}|\xi|^2 + (\frac{1}{128} + \frac{1}{1024})k^2 < \frac{1}{8}(|\xi|^2 + k^2/4)$ (since $9/1024 < 1/32$), leaving a lower bound $\frac{3}{8} - \frac{1}{8} = \frac{1}{4}(|\xi|^2 + k^2/4)$ and hence $e^{\Phi} R_0 e^{-\Phi} = B_{k/2}^{1/2} T_{0, \Phi} B_{k/2}^{1/2}$ with $\|T_{0, \Phi}\|_{\mathrm{op}} \le 4$. Applying the same factorization as $T_1$ with $w_2(x) := \frac{k}{32}\mathrm{dist}(x, B_{4 R_1})$ and $a = k/2$ (noting $(d - 1)/(4 R_1) < k/64$, so $\int e^{-w_2} dx \le 2\omega_d(4 R_1)^d$) yields $|T_2| \le 2\omega_d(4 R_1)^d 16^m k^{d - 2m}$.

For $T_3$, let $J : L^2(\Omega^c) \hookrightarrow L^2(\mathbb{R}^d)$ be extension by zero, $J^* : L^2(\mathbb{R}^d) \to L^2(\Omega^c)$ restriction, and $\widetilde R_\theta := J R_\theta J^*$ on $L^2(\mathbb{R}^d)$. Because $(1 - \chi_1)\widetilde R_\theta$ maps into $H^2(\mathbb{R}^d)$ and $P_\theta \equiv P_{0,\theta}^{\mathrm{rot}}$ on $\mathrm{supp}(1 - \chi_1)$, we have $(P_{0,\theta}^{\mathrm{rot}} - z^2)(1 - \chi_1)\widetilde R_\theta = (1 - \chi_1) - K_1^{\mathrm{comm}}\widetilde R_\theta$ on $L^2(\mathbb{R}^d)$, where $K_1^{\mathrm{comm}} := [-e^{-2i\theta}\Delta, \chi_1]$ is supported in $\{2 R_1 \le r \le \frac{5}{2} R_1\}$. Left-multiplying by $R_0$ gives the exact cutoff resolvent identity on $L^2(\mathbb{R}^d)$:
$$\widetilde R_\theta - R_0 \;=\; \chi_1 \widetilde R_\theta - R_0 \chi_1 - R_0 K_1^{\mathrm{comm}} \widetilde R_\theta.$$
Telescoping $(1 - \chi_0)(\widetilde R_\theta^m - R_0^m) = \sum_{a+b=m-1} (1 - \chi_0) R_0^a (\widetilde R_\theta - R_0) \widetilde R_\theta^b$ therefore yields three terms per $(a, b)$: (i) the commutator term $-(1 - \chi_0) R_0^{a+1} K_1^{\mathrm{comm}} \widetilde R_\theta^{b+1}$, (ii) the left cutoff term $+(1 - \chi_0) R_0^a \chi_1 \widetilde R_\theta^{b+1}$ (present only for $a \ge 1$, since $(1 - \chi_0)\chi_1 \equiv 0$), and (iii) the right cutoff term $-(1 - \chi_0) R_0^{a+1} \chi_1 \widetilde R_\theta^b$. Set $\tilde w(x) := \frac{k}{32}\mathrm{dist}(x, B_{\frac{51}{20} R_1})$ (Lipschitz constant $k/32$, identically $0$ on $B_{\frac{51}{20} R_1} \supset \mathrm{supp}\,\chi_1$, and satisfying $\tilde w(x) \ge \frac{k}{32}(\frac{16}{5} - \frac{51}{20}) R_1 = \frac{13}{640} k R_1 > \frac{k R_1}{64}$ on $\mathrm{supp}(1 - \chi_0) \subset \{|x| \ge \frac{16}{5} R_1\}$) and $g_1 := e^{-\tilde w/(2m)}$, noting $\|g_1\|_{L^{2m}}^{2m} = \int e^{-\tilde w} dx \le 2\omega_d(\frac{51}{20} R_1)^d < 2\omega_d(4 R_1)^d$ (as $(d-1)/(\frac{51}{20} R_1) < k/8000 < k/64$). For term (i), factoring exactly as
$$(1 - \chi_0) R_0^{a+1} K_1^{\mathrm{comm}} \widetilde R_\theta^{b+1} = (1 - \chi_0)\!\left(\prod_{s=1}^{a+1} g_1 (e^{\alpha_s\tilde w} R_0 e^{-\alpha_s\tilde w}) g_1\right)\!\Big(K_1^{\mathrm{comm}} e^{-\frac{b}{m}\tilde w}(P_\theta + k^2)^{-1} e^{\frac{b}{m}\tilde w}\Big)\!\left(\prod_{r=1}^{b} g_1(e^{-\beta_r\tilde w}(P_\theta + k^2)^{-1} e^{\beta_r\tilde w}) g_1\right)\!(I + (z^2 + k^2) R_\theta)^{b+1},$$
with $\alpha_s := (2s - 1)/(2m)$ and $\beta_r := (2b - 2r + 1)/(2m)$, gives middle-factor operator norm $\|K_1^{\mathrm{comm}} A_k^{1/2}\|_{\mathrm{op}} \cdot 4 k^{-1} \le (9/R_1)(4/k) = 36/(k R_1) \le 36/6400$ (since $k R_1 \ge 3200 d \ge 6400$). For both cutoff terms (ii) and (iii), with $p \in \{a, a+1\} \subset \{1, \dots, m\}$ and $q := m - p \in \{b+1, b\}$, because $\tilde w \equiv 0$ on $\mathrm{supp}\,\chi_1$ and $\tilde\alpha_s := s/m \in (0, 1]$ obeys $|\nabla(\tilde\alpha_s \tilde w)| \le k/32$, we have the exact shifted telescoping identity
$$(1 - \chi_0) R_0^p \chi_1 \widetilde R_\theta^q \;=\; \big((1 - \chi_0) e^{-\frac{1}{2m}\tilde w}\big)\!\left(\prod_{s=1}^{p} g_1 (e^{\frac{s}{m}\tilde w} R_0 e^{-\frac{s}{m}\tilde w}) g_1\right)\!\chi_1\!\left(\prod_{r=1}^{q} g_1 (e^{-\tilde\beta_r\tilde w}(P_\theta + k^2)^{-1} e^{\tilde\beta_r\tilde w}) g_1\right)\!(I + (z^2 + k^2) R_\theta)^q,$$
with $\tilde\beta_r := (2q - 2r + 1)/(2m)$ (every intermediate weight cancels identically, and $e^{-\frac{2p+1}{2m}\tilde w}\chi_1 = \chi_1 = \chi_1 e^{-\frac{q}{m}\tilde w}$). Since $k R_1 \ge 3200 d$ and $m = \lfloor d/2 \rfloor + 1 \le d$, the leading operator norm obeys $\|(1 - \chi_0) e^{-\frac{1}{2m}\tilde w}\|_{\mathrm{op}} \le e^{-k R_1/(128 m)} \le e^{-25}$. In all three terms (i) to (iii), the $m$ Schatten factors in $\mathfrak{S}_m$ contribute at most $4^m \cdot 2^{2(a+1)} \|g_1\|_{L^{2m}}^{2m} k^{d - 2m} \le 16^m \cdot 2\omega_d (4 R_1)^d k^{d - 2m}$, and the combined prefactor of (i), (ii), and (iii) for each $(a, b)$ is at most $\frac{36}{6400} + 2 e^{-25} < \frac{1}{100} < 1$. Multiplying by $(2521 \kappa_{\min}^{-2/3} k^{2/3})^{b+1}$ and summing over the $m$ terms ($16 \cdot 2521 = 40336$) gives $|T_3| \le 2 m\omega_d(4 R_1)^d (40336)^m \kappa_{\min}^{-2m/3} k^{d - 2m + 2m/3}$. Adding $|T_1| + |T_2| + |T_3|$ (noting $2 + 2 + 2m \le 4m$ for $m \ge 2$) yields Lemma 2. $\square$

## Link E: Fixed-$k$ Fermi-Coordinate Schatten $\mathfrak{S}_m$ Combes-Thomas Telescoping on $\mathcal{E}_k$ {#sec.linke}

Fix $k \ge 10 K_1(\Omega)$ and consider any $z \in \mathcal{E}_k = \{z \in \mathbb{C} : |z| \in [k/2, 2k],\; \mathrm{Im}\, z > 0,\; \mathrm{Re}(-z^2) \ge k^2/6\}$ (excluding the lower half-plane where $(-\Delta - z^2)^{-1}$ is not the physical $L^2$ resolvent). Notice that $\mathcal{E}_k$ contains both the entire top sector $W_k^{\mathrm{top}}$ (where $\mathrm{Im}\, z > 0$ and $\mathrm{Re}(-z^2) \ge (1/\sqrt{2}) r^2 \ge k^2/(4\sqrt{2}) > k^2/6$) and the Cauchy disk $\mathcal{D}_k := \{z = i w : |w - k| \le k/4\}$, where $\mathrm{Im}\, z = \mathrm{Re}\, w \ge 3k/4 > 0$, $|z| = |w| \in [3k/4, 5k/4] \subset [k/2, 2k]$, and writing $w = k + u + iv$ with $u^2 + v^2 \le k^2/16$,
$$\mathrm{Re}(-z^2) = \mathrm{Re}(w^2) = (k + u)^2 - v^2 \ge k^2 + 2ku + 2u^2 - \frac{k^2}{16} = 2\left(u + \frac{k}{2}\right)^2 + \frac{7}{16} k^2 \ge \frac{9}{16} k^2 > \frac{1}{6} k^2.$$
For every $z \in \mathcal{E}_k$ and every $\xi \in \mathbb{R}^d$, the quadratic form $a_z(u) := \|\nabla u\|^2 - z^2\|u\|^2$ satisfies $\mathrm{Re}\, a_z(u) \ge \|u\|_1^2 := \|\nabla u\|^2 + \frac{k^2}{6}\|u\|^2$.

Set $H := 1 + M_h/\rho$, $s := \rho/(1024 d^2 H)$, and the Fermi collar radius $r := s/8 = \rho/(8192 d^2 H)$. By Cauchy's polydisk estimate on $|u|_\infty \le \rho/2$, $|\partial_{ij} h_{y_0}| \le 8 M_h/\rho^2$, so $\|D^2 h_{y_0}\| \le 8 d H/\rho$ and hence $\kappa_{\max} \le 8 d H/\rho$, giving $1/\kappa_{\max} \ge 1024 d r$. By Blaschke's rolling-ball theorem and convexity of $\Omega$, the reach of $\partial\Omega$ is at least $1/\kappa_{\max}$ on the interior side and $+\infty$ on the exterior side. Therefore the signed-distance Fermi coordinate map $(u, \nu) \mapsto (u, h_{y_0}(u)) + \nu \hat\nu(u)$ ($\nu > 0$ exterior, $\nu < 0$ interior) is a real-analytic diffeomorphism on $|u|, |\nu| \le 2r$ with closest-point foot $y(x) \in \partial\Omega$ independent of the base chart $y_0$! This resolves the chart-dependence defect of vertical shear coordinates: defining for $x$ in the collar $\{0 < \nu \le r_c\}$ ($r_c := r/4$) with nearest boundary foot $y = y(x)$ the bounded, non-differentiated multiplier
$$\phi(x; y_0) := \frac{\mathbf{1}_{|y(x) - y_0| < 1/k}}{\sigma(\partial\Omega \cap B(y(x), 1/k))},$$
we have $\int_{\partial\Omega} \phi(x; y_0)\, d\sigma(y_0) \equiv 1$ identically at every point $x$ of the collar (not only on $\partial\Omega$), $\phi(\cdot; y_0)$ depends only on $u$ inside the local sheet of $y_0$ (extended by zero outside), and $0 \le \phi(x; y_0) \le (1.02)^{d-1} k^{d-1}/\omega_{d-1}$.

In Fermi coordinates $(u, \nu)$ around $y_0$, the Euclidean metric is block-diagonal $g_{ij}(u, \nu)\, du^i du^j + d\nu^2$ with no normal-tangential cross terms. On the complex polydisk of radius $8r$, $\|g - I\| \le 0.01$ and $W := g^{-1} - I$ satisfies $\|W\| \le 1/64$ with $W(0, 0) = 0$. Passing to half-densities via $J := (\det g)^{1/2}$ and $\sigma := \frac{1}{4}\log\det g$, the conjugated Laplacian acts in form sense as
$$J^{1/2}(-\Delta) J^{-1/2} = -\partial_\nu^2 - \partial_i(\delta_{ij} + W_{ij})\partial_j - V, \qquad V := -\partial_a(G^{ab}\partial_b \sigma) - G^{ab}\partial_a\sigma\,\partial_b\sigma,$$
where $G = g^{-1} \oplus 1$ and Cauchy's estimate from radius $8r$ to $2r$ yields $|V| \le d^3/(2560 r^2)$. Writing $y = (u, \nu)$ and decomposing into homogeneous Taylor parts $W_\ell(y)$ ($\ell \ge 1$, $\|W_\ell(y)\| \le \frac{1}{64}(|y|/(8r))^\ell$) and $V_\ell(y)$ ($\ell \ge 0$, $|V_\ell(y)| \le \frac{d^3}{2560 r^2}(|y|/(2r))^\ell$), assign total scaling weight $\ell$ to $B_\ell := -\partial_i W_{\ell, ij}\partial_j - V_{\ell-2}$ ($V_{-1} := 0$). Fix a smooth cutoff $\chi$ with $\chi \equiv 1$ on $|y| \le r$ and $\mathrm{supp}\,\chi \subset \{|y| \le 2r\}$, define the global cut form perturbation $\mathfrak{B} := -\partial_i(\chi W)_{ij}\partial_j - \chi V$ on $\mathbb{R}^d$, and define the global remainder $\mathfrak{r}_n := \mathfrak{B} - \sum_{\ell=1}^n B_\ell$. Combining the convergent Taylor tail on $|y| \le r$ with the finite-sum bound on $|y| > r$ gives globally for all $y \in \mathbb{R}^d$ (handling $n = 0$ via the uniform cut potential directly):
$$|W\text{-part of }\mathfrak{r}_n| \le \frac{1}{29}\left(\frac{|y|}{r}\right)^{n+1}, \qquad |V\text{-part of }\mathfrak{r}_n| \le \frac{3 d^3}{2560 r^2}\left(\frac{|y|}{r}\right)^{n-1}.$$

Fix the explicit Fermi-coordinate analytic growth parameter and truncation order:
$$A_2(\Omega) := \frac{5000\, d^5 H}{\rho}, \qquad N := \left\lfloor \frac{k}{100 e A_2(\Omega)} \right\rfloor, \qquad c_{\mathrm{an}}(\Omega) := \min\!\left(\frac{1}{50 e A_2(\Omega)},\; \frac{r}{224}\right) = \frac{1}{50 e A_2(\Omega)}.$$
Let $R_F := (-\Delta_{\mathbb{R}^d} - z^2)^{-1}$ be the flat whole-space resolvent and $R_D$ the flat resolvent with Dirichlet condition on $\{\nu = 0\}$ decoupling the two half-spaces, and let $R_{F, \mathfrak{B}} := (-\Delta + \mathfrak{B} - z^2)^{-1}$ and $R_{D, \mathfrak{B}}$ be the corresponding perturbed resolvents. Expanding the $m$-th power difference $\mathbf{1}_{\nu > 0}(R_{D, \mathfrak{B}}^m - R_{F, \mathfrak{B}}^m)\mathbf{1}_{\nu > 0}$ by total scaling weight up to $N$ defines the weight-$L$ terms $\mathcal{A}_{L, y_0}(z)$ and the fixed-$k$ holomorphic model
$$\widetilde{Q}_{m, N}^{(k)}(z) := -|\Omega|\, K_0^{(m)}(z; 0, 0) + \int_{\partial\Omega} \sum_{L=0}^{N} \mathrm{Tr}_{L^2(\mathbb{R}^{d-1}\times \mathbb{R}_+)}\!\big(\phi(\cdot; y_0)\mathcal{A}_{L, y_0}(z)\big)\, d\sigma(y_0).$$

```{=latex}
\begin{lemma}[Fermi-Coordinate Elliptic Analytic Approximation and Explicit Holomorphic Model Bounds]\label{lem:3}
```

Define the explicit constants
$$C_0(\Omega) := 3600\,(1.02)^d\, m \left(\frac{5}{2}\right)^m (d + 1)(d - 1)!\, \omega_d \left(\frac{16}{\pi}\right)^d |\partial\Omega|,$$
$$C_{\mathrm{rep}}(\Omega) := 32\, m \left(\frac{4}{3}\right)^m (d + 1)\,\frac{\omega_d^2}{\omega_{d-1}}\,(23 d)^d\, |\partial\Omega|, \qquad C_{\mathrm{far}}(\Omega) := 1.5 \times 10^5\, m \left(\frac{5}{4}\right)^m (d + 1)\,\omega_d^2 \left(\frac{R_{\max}}{2\pi}\right)^d r^{-1},$$
$$C_+^*(\Omega) := 4 C_0(\Omega) + C_{\mathrm{rep}}(\Omega) + C_{\mathrm{far}}(\Omega), \qquad C_0^*(\Omega) := |\Omega|\, 2^{2m - d} + 3\left(\frac{5}{2}\right)^{2m + 1 - d}\frac{C_0(\Omega)}{10 K_1(\Omega)},$$
$$C_2(\Omega) := 2^m (m - 1)!\left(\frac{5}{4}\right)^{2m + 1 - d}\cdot 200 A_2(\Omega)\, C_0(\Omega) + \frac{(d - 1) b_d |\partial\Omega|}{20 K_1(\Omega)}\, A_2(\Omega)^2.$$
Then for every $k \ge 10 K_1(\Omega)$:

1. Uniformly for all $z \in \mathcal{E}_k$,
   $$\big|F_m(z) - \widetilde{Q}_{m, N}^{(k)}(z)\big| \;\le\; C_+^*(\Omega)\, k^{d - 1 - 2m}\, e^{-c_{\mathrm{an}}(\Omega)\, k}.$$
2. Writing $w := -iz$, the model $\widetilde{Q}_{m, N}^{(k)}(iw)$ is a finite sum of real-coefficient terms $w^{d - 1 - 2m - L} \sum_{j=0}^L b_{L, j}^{(k)} w^j$ plus $-|\Omega| K_0^{(m)}(iw; 0, 0)$. It satisfies $|\widetilde{Q}_{m, N}^{(k)}(z)| \le C_0^*(\Omega)\, k^{d - 2m}$ throughout all of $W_k^{\mathrm{full}}$, and at $z = k + i0$ its $L = 0$ leading term reproduces $W_d'(k) + B_d'(k)$ identically while the sum of the $L = 0$ Jacobian deviation and all $1 \le L \le N$ terms contributes at most $C_2(\Omega)\, k^{d - 3}$ to $s_{\mathrm{ext}}'(k)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-3
label: PROVED
-->

*Proof of Lemma 3.* We establish Part 1 in four self-contained steps using only quadratic-form (first-derivative) weights so that no distributional second derivative or interface delta term arises at $\nu = 0$.

1. *Weighted form coercivity (Lemma E1) and continuous boundary-distance pivot (Lemma E2).* For any real Lipschitz weight $q$ with $|\nabla q|^2 \le k^2/32$ (clipped at both ends and passed to weak limits), $\mathrm{Re}\, a_z(e^q v, e^{-q} v) = \|\nabla v\|^2 + \mathrm{Re}(-z^2)\|v\|^2 - \||\nabla q| v\|^2 \ge (1 - 6/32)\|v\|_1^2 = \frac{13}{16}\|v\|_1^2$, so by Lax-Milgram $e^q R_z e^{-q} : H^{-1} \to H^1$ has norm at most $16/13 < 5/4$ for both $R_F$ and $R_D$ (and for any Dirichlet open subset). Conjugating a divergence form $\partial_i X_{ij}\partial_j$ by such weights multiplies its norm by at most $(1 + \sqrt{6/32})^2 \le 2.06$, so the cut perturbation $\mathfrak{B}$ has conjugated form norm at most $1/23$ and the perturbed resolvents $e^q R_{F,\mathfrak{B}} e^{-q}, e^q R_{D,\mathfrak{B}} e^{-q}$ have norm at most $\frac{5}{4}(1 - 5/92)^{-1} \le 1.33$. Next, set $\eta(\nu) := (1 - k|\nu|)_+$ and let $\mathfrak{F} := -\Delta - z^2$ denote the whole-space form operator restricted to the zero-trace subspace $H_0^1(\{\nu \neq 0\})$. Since $u = (R_F - R_D) f$ solves $(-\Delta - z^2) u = 0$ for $\nu \neq 0$ and $u - \eta R_F f \in H_0^1(\{\nu \neq 0\})$, we obtain the exact form-domain pivot identity
   $$\Delta_0 := R_F - R_D = (1 - R_D \mathfrak{F})\, \eta\, R_F.$$
   Conjugating by the continuous Lipschitz weight $b(\nu) := \frac{k}{8}|\nu|$ (and simultaneously by an orthogonal tangential weight of slope $\le k/8$, keeping $|\nabla q|^2 \le 2(k/8)^2 = k^2/32$) gives $e^b \Delta_0 e^b = (1 - e^b R_D \mathfrak{F} e^{-b})(e^{2b}\eta)(e^{-b} R_F e^b)$ with factor norms at most $1 + \frac{5}{4}\cdot 28 = 36$, $5.3$ (since $|e^{2b}\eta| \le 1$ and $|(e^{2b}\eta)'| \le 1.29 k$), and $5/4$, yielding $\|e^b \Delta_0 e^b\|_{H^{-1} \to H^1} \le 239 < 2^8$. The identical argument with $\mathrm{dist}(x, \partial\Omega)$ in place of $|\nu|$ holds in the true geometry $\Omega^c$.

2. *Weighted Kato-Seiler-Simon trace factorization and weight-$L$ bounds.* Set $S := (-\Delta + k^2/6)^{-1/2}$. Every resolvent factors as $S Y S$ with $\|Y\|_{\mathrm{op}} \le 1.33$ (or $2^8$ for $\Delta_0$) even after conjugation, while every form perturbation $B$ satisfies $\|S B S\|_{\mathrm{op}} \le \|B\|_{H^1 \to H^{-1}}$. In a chain with $m + j$ resolvents and $j$ form perturbations, each perturbation absorbs two $S$ factors, leaving $2m$ unpaired $S$ factors across the $m$ plain junctions (including the $\phi$-window junction by cyclicity). Orienting the cycle from $\phi$, let the tangential weight increase monotonically from $0$ to $\frac{k}{8}|u|$ (paying at most $e^{1/7}$ on $\mathrm{supp}\,\phi$ where $|u| \le 1.02/k$), and let the normal weight $\frac{k}{8}|\nu|$ decay monotonically away from $\Delta_0$ on both sides. At each divergence slot, place the weight mismatch between the two first derivatives (each shifted by its adjacent weight); at each plain junction, place half the allocated decay on each adjacent $S$, avoiding any commutator $[S, \gamma]$. Budget half the weight to polynomial slots (justifying unbounded polynomial insertions by truncation and dominated convergence with spare exponential decay), one quarter to the $2m$ Schatten factors $\gamma$ ($\gamma^{2m} = e^{-(k/32)(|u| + |\nu|)}$), and one quarter for exponential gain. By Kato-Seiler-Simon in $\mathfrak{S}_{2m}$ and Hölder's inequality, the $2m$ Schatten factors contribute at most $C_S k^{-2m}$ with $C_S = (2\pi)^{-d} [6(d+1)\omega_d][2\omega_{d-1}(d-1)!\, 32^d]$, which multiplied by $(1.02)^{d-1}(k^{d-1}/\omega_{d-1})|\partial\Omega|$ gives $12(1.02)^{d-1}(d+1)(d-1)!\,\omega_d(16/\pi)^d |\partial\Omega| k^{d-1-2m}$. Allocating weight share $\ell/(16 L)$ of $k|y|$ to each slot of weight $\ell$ (using $\sup_t t^\ell e^{-\ell k t/(16 L)} = (16 L/(e k))^\ell$ and handling potential slots of weight $\ell \ge 2$ via $18 d^3/(2560(kr)^2) q^{\ell-2}$ and $\ell = 1$ directly) bounds each slot by $b q^\ell$ with $q := 16 L/(e k r)$ and $b \le d^3/100$. Summing over $\binom{m+j-1}{j} \le 2^{m+j-1}$ placements, at most $m + j \le m 2^j$ telescoping insertions of $\Delta_0$, and $\binom{L-1}{j-1}$ compositions of $L$ into $j$ parts yields
   $$\big|P_L(w)\big| := \left|\int_{\partial\Omega} \mathrm{Tr}\!\big(\phi(\cdot; y_0)\mathcal{A}_{L, y_0}(iw)\big)\, d\sigma(y_0)\right| \;\le\; M_L := C_0(\Omega)\, k^{d - 1 - 2m} \left(\frac{A_2(\Omega) L}{k/2}\right)^L,$$
   since $(1 + 5 b) q \le 0.59 (d^3/r) L/(k/2) \le A_2(\Omega) L/(k/2)$ for $A_2(\Omega) = 5000 d^5 H/\rho$. For the truncation remainder beyond weight $N$, the exact finite identity
   $$\mathfrak{B}^{\otimes j} = \sum_{\sum \ell_i \le N} B_{\ell_1} \otimes \cdots \otimes B_{\ell_j} + \sum_{i=1}^j \sum_{\ell_1 + \cdots + \ell_{i-1} \le N} B_{\ell_1} \otimes \cdots \otimes B_{\ell_{i-1}} \otimes \mathfrak{r}_{N - \ell_1 - \cdots - \ell_{i-1}} \otimes \mathfrak{B}^{\otimes(j-i)}$$
   assigns total weight $N + 1$ to every remainder branch while the trailing unexpanded $\mathfrak{B}$ factors have norm $\le 1/23$ (geometric suffix $23/18$), bounding the truncation tail by $1.28\, C_0(\Omega) k^{d-1-2m}(A_2(N+1)/(k/2))^{N+1} \le C_0(\Omega) k^{d-1-2m} e^{-k/(65 A_2(\Omega))}$.

3. *Exact two-sided chart transfer back to $\Omega^c$ and far-field tail.* Let $T$ denote the half-density Fermi coordinate transfer multiplied by a linear radial ramp $\xi$ equal to $1$ on $|y| \le r/2$ and $0$ outside $|y| \le r$ (slope $2/r$), and set $\phi' := \phi\mathbf{1}_{0 < \nu \le r_c}$. For both the Dirichlet and free $m$-th powers separately, use the exact two-sided resolvent transfer identity
   $$R_{\mathrm{true}}^m T - T R_{\mathrm{model}}^m \;=\; \sum_{a+b=m-1} R_{\mathrm{true}}^{a+1}\,(T P_{\mathrm{model}} - P_{\mathrm{true}} T)\, R_{\mathrm{model}}^{b+1},$$
   sandwiched between window factors $\phi'^{1/2}$ on both sides before tracing (where $T$ reduces to the exact coordinate identification, while the commutator $T P_{\mathrm{model}} - P_{\mathrm{true}} T$ is supported strictly in the annulus $r/2 \le |y| \le r$ with form norm at most $20/(kr)$ in physical norms). Placing the clipped radial weight $\frac{k}{8}\mathrm{clip}_{[0.26 r,\, 0.49 r]}(|y|)$ on the model leg earns $e^{-kr/48}$ across the gap from the window to the annulus, while distributing KSS weights $k(|y| - r)_+/(64 m)$ per $S$ (vanishing on both the window and annulus, disjoint from the clipped ramp) gives spatial integral at most $2\omega_d r^d$ and (with $x := k r$ and $x^d e^{-x(1/48 - 1/224)} \le (23 d)^d$) bounds the collar-replacement trace by $C_{\mathrm{rep}}(\Omega) k^{d-1-2m} e^{-k r / 224}$. In the exterior far region $\{\mathrm{dist}(x, \partial\Omega) > r_c\}$, Lemma E2 in the true geometry with $\frac{k}{32}\mathrm{dist}$ distributed among the $2m$ factors leaves at least $\frac{k}{16}\mathrm{dist}$ at the far window, yielding spatial integral at most $2\omega_d R_{\max}^d$ and (using $k e^{-kr/128} \le 128/(e r)$) far-region trace at most $C_{\mathrm{far}}(\Omega) k^{d-1-2m} e^{-kr/128}$; discarding the model trace on $\{\nu > r_c\}$ costs at most $2 C_0(\Omega) k^{d-1-2m} e^{-kr/128}$. Since all Dirichlet resolvents are decoupled across $\partial\Omega$, the exterior indicator $\mathbf{1}_{\nu > 0}$ selects the exterior block while the interior free trace contributes $-|\Omega| K_0^{(m)}(z; 0, 0)$ identically. Because $c_{\mathrm{an}}(\Omega) = 1/(50 e A_2(\Omega)) < \min(1/(65 A_2(\Omega)), r/224)$, summing the four pieces proves Part 1 with $C_+^*(\Omega) = 4 C_0(\Omega) + C_{\mathrm{rep}}(\Omega) + C_{\mathrm{far}}(\Omega)$.

4. *Distributional integrated diagonal and Part 2.* For each weight $L$, define the $\nu$-integrated diagonal of $\mathcal{A}_{L, y_0}(iw)$ first as a distribution tested against compactly supported tangential multipliers in $u$: because $\mathcal{A}_{L, y_0}(iw)$ is built from the $u$-translation-invariant flat resolvent $(P_0 + w^2)^{-1}$ and real homogeneous polynomial differential operators of total weight $L$, translation covariance in $u$ makes its translates polynomial of degree $\le L$, and dilation scaling gives the exact real-coefficient form $\sum_{|\alpha| \le L} c_\alpha u^\alpha w^{d-1-2m-L+|\alpha|}$ (extended holomorphically from $w > 0$ to $\mathcal{E}_k$). Integrating against the real $z$-independent window $\phi(u; y_0)\, du\, d\sigma(y_0)$ yields $P_L(w) = w^{d-1-2m-L} p_L(w)$ where $p_L(w) = \sum_{j=0}^L b_{L, j}^{(k)} w^j$ has strictly real coefficients. For $L = 0$, the integrated density $a_{0, 0} w^{d-1-2m}$ is constant in $(y_0, u)$, and on $|u| \le 1.02/k$ the Jacobian deviation $du/d\sigma - 1$ is at most $\frac{1}{2} A_2(\Omega)^2 k^{-2}$, reproducing $B_d'(k)$ identically up to $\frac{(d-1) b_d |\partial\Omega|}{20 K_1(\Omega)} A_2(\Omega)^2 k^{d-3}$.

For every $0 \le L \le N$, on the Cauchy disk $|w - k| \le k/4$ (contained in $\mathcal{E}_k$) we have $|w| \le 5k/4$, hence $|p_L(w)| \le S_L := (5k/4)^{2m + 1 - d + L} M_L$. Expanding $p_L(w) = \sum_{r=0}^L d_r(w - k)^r$, Cauchy's inequality gives $|d_r| \le S_L (4/k)^r$. Re-expanding $(w - k)^r = \sum_{j=0}^r \binom{r}{j}(-k)^{r-j} w^j$ yields $b_{L, j}^{(k)} = \sum_{s=0}^{L-j} d_{j+s}\binom{j+s}{s}(-k)^s$. Using $\binom{j+s}{s} \le \binom{L}{s}$ for $j + s \le L$ gives
$$|b_{L, j}^{(k)}|\, k^j \;\le\; S_L\, 4^j \sum_{s=0}^{L-j} \binom{L}{s} 4^s \;\le\; S_L\, 4^j \cdot 5^L \;\le\; \left(\frac{5}{4}\right)^{2m + 1 - d} 25^L\, k^{2m + 1 - d + L}\, M_L = \left(\frac{5}{4}\right)^{2m + 1 - d} C_0(\Omega)\, k^L \left(\frac{50 A_2(\Omega) L}{k}\right)^L.$$
Since $L \le N$, the ratio obeys $\frac{50 A_2 L}{k} \le \frac{25}{50 e} < \frac{1}{5}$. Converting each monomial $w^{d - 1 - 2m - L + j}$ to $s_{\mathrm{ext}}'(k) = -\frac{2k}{\pi}\mathrm{Im}((\widetilde{Q}_{m, N}^{(k)})^{(1-m)}(k^2 + i0))$ multiplies $|b_{L, j}^{(k)}| k^{d - 1 - 2m - L + j}$ by at most $2^m (m - 1)!\, k^{2m - 1}$ (whether the exponent $\beta = (d - 1 - 2m - L + j)/2$ is a half-integer, where $|\prod_{r=1}^{m-1}(\beta + r)| \ge 2^{-(m-1)}$, or an integer in $[-m+1, -1]$, where a single logarithm produces $-\pi$ cancelling $1/\pi$ with prefactor $\le (m - 1) 2^{m-2}$). Summing over $0 \le j \le L$ (factor $L + 1$) and ALL $1 \le L \le N$ gives
$$\sum_{L=1}^{N} (L + 1)\left(\frac{50 A_2 L}{k}\right)^L \;\le\; \frac{50 A_2}{k}\sum_{L=1}^{\infty} L(L + 1)\left(\frac{1}{5}\right)^{L-1} = \frac{50 A_2}{k}\cdot\frac{125}{32} \;<\; \frac{200 A_2(\Omega)}{k},$$
bounding the total $1 \le L \le N$ contribution to $s_{\mathrm{ext}}'(k)$ by $2^m (m - 1)! (5/4)^{2m+1-d} \cdot 200 A_2(\Omega) C_0(\Omega) k^{d - 3}$ and establishing $C_2(\Omega)$. Finally, for any $z \in W_k^{\mathrm{full}}$, $w = -iz$ satisfies $|w| \in [k/2, 2k]$ and $|w - k| < 3k$, so $|p_L(w)| \le 2 \cdot 12^L S_L$ and $|w|^{d-1-2m-L} \le (k/2)^{d-1-2m-L}$ give $|P_L(w)| \le 2(5/2)^{2m + 1 - d} C_0(\Omega) k^{d - 1 - 2m} (60 A_2 L/k)^L$ with ratio $\frac{30}{50 e} < \frac{1}{4}$ ($\sum_{L=0}^\infty (1/4)^L = 4/3 < 3/2$). Adding the interior free-space term $|-|\Omega| K_0^{(m)}(z; 0, 0)| \le |\Omega|\, 2^{2m - d} k^{d - 2m}$ yields $|\widetilde{Q}_{m, N}^{(k)}(z)| \le C_0^*(\Omega) k^{d - 2m}$ on $W_k^{\mathrm{full}}$. $\square$

## Link F: Two-Constants Interpolation and Reality Normalization at $\tau_0 = -k^2$ {#sec.linkf}

We now transfer the elliptic exponential bound of Lemma 3 down to the real axis $z = k + i0$ via Nevanlinna's Two-Constants theorem [Nev70] and convert the resolvent trace $F_m$ back to the scattering-phase derivative $s_{\mathrm{ext}}'(k)$ without losing control of real polynomial integration constants.

```{=latex}
\begin{lemma}[Pointwise High-Frequency Scattering-Phase Derivative Bound]\label{lem:4}
```

Set
$$c_{\mathrm{net}}(\Omega) := \frac{c_{\mathrm{hm}} c_*}{2}\, \kappa_{\min}^{2/3}\, c_{\mathrm{an}}(\Omega) > 0, \qquad c_{\mathrm{hm}} := 0.0476,$$
$$C_{\mathrm{TC}}(\Omega) := \max\!\left(C_-(\Omega) + C_0^*(\Omega)\kappa_{\min}^{-2m/3},\;\; \frac{C_+^*(\Omega)\kappa_{\min}^{-2m/3}}{10 K_1(\Omega)}\right), \qquad C_3(\Omega) := (m - 1)\, 2^{m - 1}\, C_{\mathrm{TC}}(\Omega).$$
Then for every $k \ge 10 K_1(\Omega)$,
$$\Big|s_{\mathrm{ext}}'(k) - W_d'(k) - B_d'(k)\Big| \;\le\; C_2(\Omega)\, k^{d - 3} + C_3(\Omega)\, k^{d - 1 + \frac{2}{3} m}\, \exp\!\big(-c_{\mathrm{net}}(\Omega)\, k^{1/3}\big).$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-4
label: PROVED
-->

*Proof of Lemma 4.* Apply Nevanlinna's Two-Constants theorem to $H_k(z) := F_m(z) - \widetilde{Q}_{m, N}^{(k)}(z)$ on the interpolation wedge $W_k^{\mathrm{interp}} = \{r e^{i\alpha} : r \in [k/2, 2k],\; -\alpha_- \le \alpha \le 3\pi/8\}$ (which becomes a rectangle of width $2\log 2$ and height $3\pi/8 + \alpha_-$ under $\log z$). Since $\kappa_{\min}^{-2/3} k^{2/3} \ge 100 > 1$ for $k \ge 10 K_1(\Omega)$, Lemma 3 gives $|H_k(z)| \le C_{\mathrm{TC}}(\Omega)\, k^{d - 2m + \frac{2}{3} m} e^{-c_{\mathrm{an}}(\Omega) k}$ on the top edge $\alpha = 3\pi/8$, while Lemmas 2 and 3 give $|H_k(z)| \le C_{\mathrm{TC}}(\Omega)\, k^{d - 2m + \frac{2}{3} m}$ on the remaining three edges. At $z = k e^{i\alpha}$ with $\alpha \in [0, 3\pi/8]$, translate the log-rectangle to $[-L, L] \times [0, H]$ with $L := \log 2$ and $H := 3\pi/8 + \alpha_- < 1.18$ (since $\alpha_- < 10^{-4}$ for $k \ge 10 K_1$). The explicit positive harmonic barrier $h(x, y) := \cos(\frac{\pi x}{2L})\sinh(\frac{\pi y}{2L})/\sinh(\frac{\pi H}{2L})$ vanishes on the left, right, and bottom edges and satisfies $h \le 1$ on the top edge $y = H$, so by the maximum principle
$$\omega_{\mathrm{top}}(\log k, \alpha) \;\ge\; \omega_{\mathrm{top}}(\log k, 0) \;\ge\; h(0, \alpha_-) \;\ge\; \frac{\pi/(2\log 2)}{\sinh(\pi H/(2\log 2))}\,\alpha_- \;>\; 0.31\,\alpha_- \;>\; c_{\mathrm{hm}}\,\alpha_-,$$
where $c_{\mathrm{hm}} := 0.0476$ (certified strictly below $0.31 < (\pi/(2\log 2))/\sinh(2.68)$ in both exact rational arithmetic and outward-rounded C99 interval arithmetic in Section 7). Hence, for all $\alpha \in [0, 3\pi/8]$,
$$\big|F_m(k e^{i\alpha}) - \widetilde{Q}_{m, N}^{(k)}(k e^{i\alpha})\big| \;\le\; C_{\mathrm{TC}}(\Omega)\, k^{d - 2m + \frac{2}{3} m}\, \exp\!\big(-c_{\mathrm{net}}(\Omega)\, k^{1/3}\big).$$

Next, set $\sigma(\mu) := s_{\mathrm{ext}}^D(\Omega, \mu)$ ($\sigma(0^+) = 0$, $\sigma'(\mu) \ge 0$ proved independently in Lemma 5 below). By the Birman-Krein trace formula [BK62, Yaf92],
$$F_m(\sqrt{\lambda}) = -\int_0^\infty \frac{\sigma'(\mu)}{(\mu - \lambda)^m}\, d\mu \qquad (\lambda \in \mathbb{C} \setminus [0, \infty)).$$
Define the dimensionally homogeneous regularized Cauchy integral
$$\Psi_0(\lambda) := (\lambda + K_1^2)^{m - 1} \int_0^\infty \frac{\sigma'(\mu)}{(\mu - \lambda)(\mu + K_1^2)^{m - 1}}\, d\mu.$$
By Lemma 5 below, $\sigma(\mu) = O(\mu^{d/2})$ with $\sigma' \ge 0$, and since $m = \lfloor d/2 \rfloor + 1 > d/2$, we have $\sigma'(\mu)/(\mu + K_1^2)^m \in L^1(0, \infty)$, justifying differentiation under the integral sign by dominated convergence. Writing $a := \lambda + K_1^2$ and $b := \mu + K_1^2$ (so $a - b = -(\mu - \lambda)$), the exact divided-polynomial identity
$$\frac{a^{m-1}}{(\mu - \lambda) b^{m-1}} \;=\; \frac{1}{\mu - \lambda} + \frac{a^{m-1} - b^{m-1}}{(\mu - \lambda) b^{m-1}} \;=\; \frac{1}{\mu - \lambda} - b^{-(m-1)} \sum_{i=0}^{m-2} a^i b^{m-2-i}$$
shows that the second term is a polynomial in $\lambda$ of degree at most $m - 2$ whose $(m - 1)$-st $\lambda$-derivative vanishes identically, leaving $\partial_\lambda^{m-1}\big(a^{m-1}/((\mu - \lambda) b^{m-1})\big) = (m - 1)!\, (\mu - \lambda)^{-m}$ inside the single convergent integral $\Psi_0(\lambda)$. Hence: (i) $\Psi_0^{(m-1)}(\lambda) = -(m - 1)!\, F_m(\sqrt{\lambda})$; (ii) $\Psi_0(\lambda) \in \mathbb{R}$ for all $\lambda < 0$; and (iii) by Plemelj's formula, $\mathrm{Im}\,\Psi_0(k^2 + i0) = +\pi\sigma'(k^2) = +\frac{\pi}{2k} s_{\mathrm{ext}}'(k)$ for all $k > 0$.

On the model side, write $\widetilde{Q}_{m, N}^{(k)}(\sqrt{\lambda})$ in powers of $(-\lambda)^{1/2} = -i\sqrt{\lambda}$ on $\mathbb{C}\setminus[0, \infty)$ (all coefficients strictly real by Lemma 3). Define $(\widetilde{Q}_{m, N}^{(k)})^{(1-m)}(\lambda)$ as the term-by-term $(m - 1)$-fold antiderivative of $(m - 1)!\, \widetilde{Q}_{m, N}^{(k)}(\sqrt{\lambda})$ using principal branches $(-\lambda)^\beta$ and $(-\lambda)^j \log(-\lambda)$ (strictly real on $\lambda < 0$), and define the finite-path $(m - 1)$-fold antiderivative normalized at $\tau_0 := -k^2$ with the exact Cauchy repeated-integration prefactor $(m - 1) = (m - 1)!/(m - 2)!$:
$$G_k(\lambda) := (m - 1)\int_{-k^2}^{\lambda} (\lambda - \tau)^{m - 2}\, \Big(F_m(\sqrt{\tau}) - \widetilde{Q}_{m, N}^{(k)}(\sqrt{\tau})\Big)\, d\tau.$$
Differentiating $(m - 1)$ times yields $G_k^{(m-1)}(\lambda) = (m - 1)(m - 2)!(F_m(\sqrt{\lambda}) - \widetilde{Q}_{m, N}^{(k)}(\sqrt{\lambda})) = (m - 1)!(F_m(\sqrt{\lambda}) - \widetilde{Q}_{m, N}^{(k)}(\sqrt{\lambda}))$ for every $m \ge 2$ (all $d \ge 2$). Setting $\Phi_k(\lambda) := -(G_k(\lambda) + (\widetilde{Q}_{m, N}^{(k)})^{(1-m)}(\lambda))$, we obtain $\Phi_k^{(m-1)}(\lambda) = \Psi_0^{(m-1)}(\lambda)$ identically on $\mathbb{C}\setminus[0, \infty)$. Moreover, on the real negative interval $\lambda \in (-4k^2, -k^2/4)$, all three functions $G_k(\lambda)$, $(\widetilde{Q}_{m, N}^{(k)})^{(1-m)}(\lambda)$, and $\Psi_0(\lambda)$ are real-valued. Hence $p_k(\lambda) := \Phi_k(\lambda) - \Psi_0(\lambda)$ is a polynomial of degree at most $m - 2$ with strictly real coefficients, so $\mathrm{Im}\, p_k(k^2 + i0) \equiv 0$ identically.

Evaluating $G_k(k^2 + i0)$ along the circular arc $\tau = k^2 e^{2i\alpha}$ from $\alpha = \pi/2$ down to $\alpha = 0$ (path length $\pi k^2$, $|k^2 - \tau|^{m-2} \le (2 k^2)^{m-2}$, applying Lemma 3 on $[3\pi/8, \pi/2]$ and the Two-Constants bound above on $[0, 3\pi/8]$) gives
$$\big|G_k(k^2 + i0)\big| \;\le\; (m - 1)\cdot \pi k^2 \cdot (2 k^2)^{m - 2} \cdot C_{\mathrm{TC}}(\Omega)\, k^{d - 2m + \frac{2}{3} m}\, e^{-c_{\mathrm{net}}(\Omega) k^{1/3}} \;=\; \frac{\pi}{2}\, C_3(\Omega)\, k^{d - 2 + \frac{2}{3} m}\, e^{-c_{\mathrm{net}}(\Omega) k^{1/3}}.$$
Taking $\frac{2k}{\pi}\mathrm{Im}\,\Psi_0(k^2 + i0) = -\frac{2k}{\pi}\mathrm{Im}\big((\widetilde{Q}_{m, N}^{(k)})^{(1-m)}(k^2 + i0) + G_k(k^2 + i0)\big)$ (where the factor $\pi$ cancels identically) and combining with Lemma 3 yields the stated inequality for all $k \ge 10 K_1(\Omega)$. $\square$

## Link G: Rellich-Wigner-Smith Monotonicity, Heat-Trace Initial Bound, and Piece A Closure {#sec.linkg}

To integrate Lemma 4 from $k_0 := 10 K_1(\Omega)$ up to $k$ without any non-effective constant, we establish both $\sigma'(\mu) > 0$ (already used in Lemma 4) and an explicit upper bound on $s_{\mathrm{ext}}^D(\Omega, k_0^2)$.

```{=latex}
\begin{lemma}[Monotonicity and Explicit Heat-Trace Initial Bound]\label{lem:5}
```

For every smooth strictly convex domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) containing $0$ with inradius $r_{\mathrm{in}} > 0$ and circumradius $R_{\max}$:

1. $s_{\mathrm{ext}}'(k) > 0$ for every $k > 0$.
2. At $k_0 := 10 K_1(\Omega)$,
   $$s_{\mathrm{ext}}^D(\Omega, k_0^2) \;\le\; C_{\mathrm{init}}(\Omega) := \frac{e\,\omega_d\, C_G(d)}{(4\pi)^{d/2}}\,\big(10 R_{\max} K_1(\Omega)\big)^d, \qquad C_G(d) := 1 + 2^{d-1}\left(\frac{d\sqrt{\pi}}{2000} + \frac{d\,\Gamma(d/2)}{2\cdot 1000^d}\right).$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-5
label: PROVED
-->

*Proof of Lemma 5.* For Part 1, we use the Rellich-Wigner-Smith identity (cf. [JK78, Section 4] and [Rob94, Section 2]). For each $\omega \in S^{d-1}$, let $u^{\mathrm{tot}}(x; k, \omega) = e^{i k x\cdot\omega} + u^{\mathrm{sc}}(x; k, \omega)$ be the Dirichlet scattering solution on $\Omega^c$. Differentiating $(\Delta + k^2) u^{\mathrm{tot}} = 0$ in $k$ gives $(\Delta + k^2)(k\partial_k u^{\mathrm{tot}}) = -2k^2 u^{\mathrm{tot}}$, while $(\Delta + k^2)(x\cdot\nabla u^{\mathrm{tot}}) = 2\Delta u^{\mathrm{tot}} = -2k^2 u^{\mathrm{tot}}$. Hence $v := k\partial_k u^{\mathrm{tot}} - x\cdot\nabla u^{\mathrm{tot}}$ satisfies $(\Delta + k^2) v = 0$ on $\Omega^c$ with boundary trace $v|_{\partial\Omega} = -(x\cdot\hat\nu)\partial_\nu u^{\mathrm{tot}}$. Applying Green's second identity to $\bar u^{\mathrm{tot}}$ and $v$ on $B_R \setminus \Omega$ gives
$$\int_{\partial B_R}\big(\bar u^{\mathrm{tot}}\partial_r v - v\partial_r\bar u^{\mathrm{tot}}\big)\, dS \;=\; \int_{\partial\Omega} (x\cdot\hat\nu)\, \big|\partial_\nu u^{\mathrm{tot}}\big|^2\, d\sigma.$$
Substituting the far-field asymptotics as $R \to \infty$ (where the incoming plane-wave terms cancel identically because $(k\partial_k - x\cdot\nabla) e^{ikx\cdot\omega} \equiv 0$, and for normalized Herglotz data the outgoing Green pairing equals $2 i k^2$ times the $S^* S'$ pairing), integrating over $\omega \in S^{d-1}$, and invoking Birman-Krein in our outgoing convention with negative eigenangles $e^{i\theta_j}$ ($s_{\mathrm{ext}}'(k) = -\frac{1}{2\pi i}\mathrm{Tr}(S(k)^* S'(k))$) yields
$$s_{\mathrm{ext}}'(k) \;=\; \frac{k^{d - 3}}{2(2\pi)^d} \int_{S^{d-1}}\int_{\partial\Omega} (x\cdot\hat\nu(y))\, \big|\partial_\nu u^{\mathrm{tot}}(y; k, \omega)\big|^2\, d\sigma(y)\, d\omega \;>\; 0 \qquad \forall k > 0.$$

For Part 2, set $t := k_0^{-2} = (10 K_1(\Omega))^{-2}$. By Part 1, $\sigma'(\mu) \ge 0$ on $[0, \infty)$, and $e^{-t\mu} \ge e^{-1}$ on $[0, k_0^2]$, so Birman-Krein gives
$$e^{-1}\, s_{\mathrm{ext}}^D(\Omega, k_0^2) \;=\; e^{-1}\int_0^{k_0^2} \sigma'(\mu)\, d\mu \;\le\; \int_0^\infty e^{-t\mu}\,\sigma'(\mu)\, d\mu \;=\; \mathrm{Tr}\!\big(e^{t\Delta_{\mathbb{R}^d}} - e^{t\Delta_{\Omega^c}^D}\big).$$
Since $\Omega \subset B_{R_{\max}}$, Brownian killing monotonicity of Dirichlet heat kernels gives $p_{B_{R_{\max}}^c}^D(t; x, x) \le p_{\Omega^c}^D(t; x, x)$ on $B_{R_{\max}}^c$, and the half-space reflection upper bound gives $p_0(t; x, x) - p_{B_{R_{\max}}^c}^D(t; x, x) \le (4\pi t)^{-d/2} e^{-(|x| - R_{\max})^2 / t}$ on $\{|x| > R_{\max}\}$. Integrating over $\mathbb{R}^d$ yields
$$\mathrm{Tr}\!\big(e^{t\Delta_{\mathbb{R}^d}} - e^{t\Delta_{\Omega^c}^D}\big) \;\le\; \frac{1}{(4\pi t)^{d/2}}\left(|B_{R_{\max}}| + d\,\omega_d \int_0^\infty (R_{\max} + s)^{d - 1} e^{-s^2 / t}\, ds\right).$$
Using $(R_{\max} + s)^{d-1} \le 2^{d-1}(R_{\max}^{d-1} + s^{d-1})$, $\int_0^\infty e^{-s^2/t}\, ds = \sqrt{\pi t}/2$, $\int_0^\infty s^{d-1} e^{-s^2/t}\, ds = \frac{1}{2}\Gamma(d/2) t^{d/2}$, and $R_{\max}/\sqrt{t} = 10 R_{\max} K_1 \ge 1000\,\kappa_{\max} R_{\max} \ge 1000$ gives the explicit $d$-valid bound in Part 2. $\square$

Integrating Lemma 4 from $10 K_1(\Omega)$ to $k$ (noting for $d = 2$ that $\int_{10 K_1}^k u^{-1}\, du = \log(k/(10 K_1)) \le \log(k R_{\max})$ because $10 K_1 R_{\max} \ge 1000\kappa_{\max} R_{\max} \ge 1000 > 1$) and using $W_d(10 K_1) + B_d(10 K_1) \ge 0$ together with Lemma 5 proves Part 1 of Theorem 1 (Piece A): for every $k \ge 10 K_1(\Omega)$,
$$s_{\mathrm{ext}}^D(\Omega, k^2) \;\le\; W_d(\Omega, k^2) + B_d(\Omega, k^2) + C_{\mathrm{init}}(\Omega) + C_A(\Omega)\, k^{d - 2}\big(\log(k R_{\max})\big)^{\mathbf{1}_{d=2}} + C_{\mathrm{exp}}(\Omega),$$
where $C_A(\Omega) := C_2(\Omega)$ for $d = 2$ and $C_A(\Omega) := C_2(\Omega)/(d - 2)$ for $d \ge 3$, and
$$C_{\mathrm{exp}}(\Omega) := \int_{10 K_1(\Omega)}^\infty C_3(\Omega)\, u^{d - 1 + \frac{2}{3} m} e^{-c_{\mathrm{net}}(\Omega) u^{1/3}}\, du \;\le\; 3\, C_3(\Omega)\, \Gamma(3 d + 2m)\, c_{\mathrm{net}}(\Omega)^{-(3d + 2m)}.$$

# Piece B: Unconditional Minorant, Morawetz-Hankel DtN Bounds, and Conditional Lower Bound on $\mathrm{Tr}(Q_2^+(k))$ {#sec.pieceb}

Steps B1, B2, Lemma 6 (large-argument Nicholson-Watson Hankel bounds), and Lemma 7 (all-dimension Morawetz-Rellich and Nicholson-Watson DtN inequality) below are proved unconditionally in all dimensions $d \ge 2$. In v1.1, we isolate the effective mirror-law Gaussian-beam boundary residual, outgoing source radiation, and reflected-packet overlap bounds into an explicit Hypothesis (H-GB) in Section 3.3, withdrawing the unproved v1.0.1 $C^3$-only, compact-support reflected-transform, and global $O(t^{-M})$ transverse-decay claims.

## Step B1: Inside-Outside Duality and Positive Minorant $Q_2^+(k)$ {#sec.stepb1}

By [Per26e, Theorem 2.1] (valid for every smooth bounded domain $\Omega \subset \mathbb{R}^d$ with connected exterior in all $d \ge 2$), whenever $k > 0$ satisfies $k^2 \notin \sigma(-\Delta_\Omega^D)$,
$$N_D(\Omega, k^2) \;=\; s_{\mathrm{ext}}^D(\Omega, k^2) - \sum_{j=1}^\infty \left\{\frac{-\theta_j(k)}{2\pi}\right\},$$
where $\{e^{i\theta_j(k)}\}_{j \ge 1}$ are the eigenvalues of the unitary exterior Dirichlet scattering matrix $S(k)$ on $L^2(S^{d-1})$ (with $S(k) - I \in \mathfrak{S}_1$). Following [Per26f], define the explicit 1-periodic degree-2 trigonometric polynomial
$$P_2^+(x) := \big(1 - \cos(2\pi x)\big)\left(\frac{9}{25} + \frac{1}{8}\cos(2\pi x) - \frac{3}{25}\sin(2\pi x)\right) = \frac{119}{400} - \frac{47}{200}\cos(2\pi x) - \frac{1}{16}\cos(4\pi x) - \frac{3}{25}\sin(2\pi x) + \frac{3}{50}\sin(4\pi x).$$
Direct rational algebra establishes all three properties of $P_2^+$:

1. *Strict nonnegativity:* We have $1 - \cos t \ge 0$, and by Cauchy-Schwarz together with the exact rational identity $(9/25)^2 - (1/8)^2 - (3/25)^2 = 3983/40000 > 0$, the second factor exceeds $0.1867 > 0$ everywhere. Hence $P_2^+(x) \ge 0$ for all $x \in \mathbb{R}$ and $P_2^+(0) = 0$.
2. *Exact mean:* $\bar P_2^+ = \int_0^1 P_2^+(x)\, dx = 9/25 - 1/16 = 119/400 = 0.2975$, so $4\bar P_2^+ = 119/100 = 1.19$.
3. *Pointwise minorant $P_2^+(x) \le \{x\}$:* Setting $g(t) := t/(2\pi) - P_2^+(t/(2\pi))$ on $[0, 2\pi)$, we have $g(0) = 0$, $g'(t) > 1/10$ on $[0, 1/10]$, and $g(t) > 1/1000$ on $[1/10, 2\pi)$ (with interior minima $g(1.2798\dots) \approx 0.003373$ and $g(3.6521\dots) \approx 0.001577$, certified via 4096-subinterval exact rational interval arithmetic in the exact-rational verifier of Section 7).

Writing $e^{i\theta_j} = e^{-2\pi i x_j}$ (so $\cos(2\pi x_j) = \cos\theta_j$ and $\sin(2\pi x_j) = -\sin\theta_j$), define the positive semidefinite trace-class operator
$$Q_2^+(k) := \frac{47}{200}\mathrm{Re}(I - S(k)) + \frac{1}{16}\mathrm{Re}(I - S(k)^2) + \frac{3}{25}\mathrm{Im}(S(k) - I) - \frac{3}{50}\mathrm{Im}(S(k)^2 - I) \;\ge\; 0.$$
Summing $P_2^+(x_j) \le \{x_j\}$ over $j \ge 1$ and taking right-hand limits $k_n \downarrow k$ yields, for every $k > 0$,
$$N_D(\Omega, k^2) \;\le\; s_{\mathrm{ext}}^D(\Omega, k^2) - \mathrm{Tr}\!\big(Q_2^+(k)\big), \qquad Q_2^+(k) \ge 0.$$

Figure 2 illustrates the two core pointwise inequalities driving Piece B: the positive rational trigonometric minorant $P_2^+(x) \le \{x\}$ constructed above and the Nicholson-Watson monotonicity of $|f_\nu(t)|^2 = t|H_\nu^{(1)}(t)|^2$ established in Lemma 7 below across all dimensions $d \ge 2$.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig2_minorant_and_hankel.pdf}
\caption{Core analytic inequalities of Piece B. (a) The non-negative rational trigonometric polynomial $P_2^+(x)$ (teal, mean $\bar P_2^+ = 119/400$, $4\bar P_2^+ = 1.19$) minorizes the sawtooth $\{x\}$ (navy dashed) on $[0, 1)$, with exact certified interior minima $0.00337$ and $0.00158$ (red dots). (b) The Watson function $|f_\nu(t)|^2 = t|H_\nu^{(1)}(t)|^2$ across dimensions $d = 2$ to $6$ ($\ell = 0$): strictly decreasing to $2/\pi$ for $\nu > 1/2$, constant $2/\pi$ for $\nu = 1/2$, and strictly increasing from $|f_0(1)|^2 \approx 0.5933 > 1/\pi$ to $2/\pi$ for $\nu = 0$, proving $Q_\nu(t) \le 0$ for every $d \ge 2$ and $t \ge 1$.}
\end{figure}

Positivity of this trace-class minorant is the key mechanism that allows us to localize the lower bound cleanly in phase space. Because $Q_2^+(k) \ge 0$, we can bound its trace from below by integrating its diagonal matrix elements over a compactly localized subset of exterior rays without losing control of the discarded grazing directions.

## Step B2: Coherent-State Resolution and Blaschke Rolling-Ball Separation {#sec.stepb2}

Fix the reference length $L_0 := R_{\max}$ and dimensionless wavenumber $\tilde k := k R_{\max}$. Equip $T^* S^{d-1} = \{(\omega, \eta) \in S^{d-1} \times \mathbb{R}^d : \eta \perp \omega\}$ with the dimensionless metric
$$d_{L_0}\big((\omega_1, \eta_1),\, (\omega_2, \eta_2)\big) := \left(|\omega_1 - \omega_2|^2 + R_{\max}^{-2}|\eta_1 - \eta_2|^2\right)^{1/2}.$$
Define the coherent state $\phi_z \in L^2(S^{d-1})$ at $z = (\omega_0, \eta_0) \in T^* S^{d-1}$ by
$$\phi_z(\omega) := A_{\tilde k}\, \chi(\tilde k^{1/4}|\omega - \omega_0|)\, e^{-i k \eta_0\cdot\omega - \frac{\tilde k}{2}|\omega - \omega_0|^2}, \qquad A_{\tilde k} := \left(\frac{\tilde k}{\pi}\right)^{\frac{d-1}{4}},$$
where $\chi \in C_c^\infty([0, 1), [0, 1])$ equals $1$ on $[0, 1/2]$. Setting $c_k := (k/(2\pi))^{d-1}$ and $A := c_k \int_{T^* S^{d-1}} |\phi_z\rangle\langle\phi_z|\, dz$, for $\tilde k \ge 16$ we have $u = |\omega - \omega_0| \le \tilde k^{-1/4} \le 1/2 < \sqrt{2}$ and $\omega\cdot\omega_0 = 1 - u^2/2 \in [1 - \frac{1}{2\tilde k^{1/2}}, 1]$ on $\mathrm{supp}\,\phi_z$, so exact Fourier inversion in $\eta_0 \in \omega_0^\perp$ yields $(A f)(\omega) = J_{\tilde k}\, f(\omega)$ identically, where
$$J_{\tilde k} := A_{\tilde k}^2 \int_{S^{d-1}} \frac{\chi(\tilde k^{1/4}|\omega - \omega_0|)^2 e^{-\tilde k|\omega - \omega_0|^2}}{\omega\cdot\omega_0}\, d\omega_0 \;\le\; 1 + \frac{d - 1}{2\tilde k}.$$
Comparing the integrands of $\|\phi_z\|_{L^2(S^{d-1})}^2$ and $J_{\tilde k}$ pointwise via $\omega\cdot\omega_0 = 1 - u^2/2 \ge 1 - \frac{1}{2\tilde k^{1/2}}$ gives the exact dimension-independent ratio bound
$$1 - \frac{1}{2\tilde k^{1/2}} \;\le\; \frac{\|\phi_z\|_{L^2(S^{d-1})}^2}{J_{\tilde k}} \;\le\; 1 \qquad (\tilde k \ge 16).$$
Substituting $u = 2\sin(s/2) = |\omega - \omega_0| \le 1/2$ gives $d\omega_0 = (1 - u^2/4)^{(d-3)/2} u^{d-2} du\, d\theta'$ and $d\omega_0/(\omega\cdot\omega_0) = (1 - u^2/4)^{(d-3)/2}(1 - u^2/2)^{-1} u^{d-2} du\, d\theta' \le (1 + u^2) u^{d-2} du\, d\theta'$ (yielding the upper bound on $J_{\tilde k}$ above), while without $(\omega\cdot\omega_0)^{-1}$ we have $(1 - u^2/4)^{(d-3)/2} \le 1$ for $d \ge 3$ and $\le 1 + u^2/4$ for $d = 2$, giving $\|\phi_z\|_{L^2(S^{d-1})}^2 \le 1 + 1/(8\tilde k) \le 2$ (hence $\|\phi_z\|_{L^2(S^{d-1})} \le \sqrt{2} < 3/2$) for all $d \ge 2$ and $\tilde k \ge 16$. For a lower bound on $J_{\tilde k}$, notice that $(1 - u^2/4)^{(d-3)/2}(1 - u^2/2)^{-1} \ge 1 - \frac{d - 1}{8} u^2$ for every $d \ge 2$ and $u \in [0, 1/2]$ (exceeding $1$ for $2 \le d \le 5$ and bounded below by Bernoulli's inequality for $d \ge 6$); restricting the integral to $\{u \le \frac{1}{2}\tilde k^{-1/4}\}$ where $\chi(\tilde k^{1/4} u) = 1$ and bounding the Gaussian tail by Markov's inequality ($1 < 4\tilde k^{1/2} u^2$ for $u > \frac{1}{2}\tilde k^{-1/4}$) yields
$$J_{\tilde k} \;\ge\; 1 - \frac{2(d - 1)}{\tilde k^{1/2}} - \frac{(d - 1)^2}{16\tilde k} \;>\; \frac{3}{4} \qquad \text{whenever } \tilde k \ge 100 d^2,$$
so $J_{\tilde k}^{-1} < 4/3$ for every $d \ge 2$ and every $\tilde k \ge 100 d^2$. Because $Q_2^+(k) \ge 0$, dropping all rays outside any measurable subset $K_\delta \subset \mathcal{I} := \{(\omega, \eta) : L(\omega, \eta) \cap \Omega \neq \emptyset\}$ gives
$$\mathrm{Tr}\!\big(Q_2^+(k)\big) = J_{\tilde k}^{-1} c_k \int_{T^* S^{d-1}} \langle \phi_z, Q_2^+(k)\phi_z\rangle\, dz \;\ge\; J_{\tilde k}^{-1} c_k \int_{K_\delta} \langle \phi_z, Q_2^+(k)\phi_z\rangle\, dz.$$
By Cauchy's surface-area projection formula, $\mathrm{Vol}(\mathcal{I}) = \omega_{d-1}|\partial\Omega|$, so $c_k \mathrm{Vol}(\mathcal{I}) = 4 B_d(\Omega, k^2)$.

For $z = (\omega_0, \eta_0) \in \mathcal{I}$, let $y_-(z), y_+(z) \in \partial\Omega$ be the entry and exit points of the oriented line $L(\omega_0, \eta_0) = \{\eta_0 + t\omega_0 : t \in \mathbb{R}\}$, with $\sin\alpha_-(z) := -\omega_0\cdot\hat\nu(y_-)$ and $\sin\alpha_+(z) := +\omega_0\cdot\hat\nu(y_+)$. Let $\kappa(z) = (\omega_{\mathrm{ref}}, \eta_{\mathrm{ref}})$ be the specularly reflected ray at $y_-$ ($\omega_{\mathrm{ref}} = \omega_0 - 2(\omega_0\cdot\hat\nu(y_-))\hat\nu(y_-)$) and $\kappa^{-1}(z) = (\omega_{\mathrm{back}}, \eta_{\mathrm{back}})$ the backward-reflected ray at $y_+$. For $\delta \in (0, 1/8]$, define the time-reversal-invariant ($J : (\omega_0, \eta_0) \mapsto (-\omega_0, \eta_0)$) transverse non-backscattering set
$$K_\delta := \Big\{z = (\omega_0, \eta_0) \in \mathcal{I} : \sin\alpha_-(z) \ge \delta,\;\; \sin\alpha_+(z) \ge \delta,\;\; |\omega_0 + \hat\nu(y_-(z))| \ge \delta,\;\; |\omega_0 - \hat\nu(y_+(z))| \ge \delta\Big\}.$$
Integrating in $(y_\pm, \omega_0)$ coordinates ($dz = |\omega_0\cdot\hat\nu(y)|\, d\sigma(y)\, d\omega_0$, with $d\omega = (1 - t^2)^{(d-3)/2} dt\, d\theta'$ and $\mathrm{Area}(S^{d-2}) = (d - 1)\omega_{d-1}$), each grazing cap $\{\sin\alpha_\pm < \delta\}$ has measure $(d - 1)\omega_{d-1}|\partial\Omega| \int_0^\delta t(1 - t^2)^{(d-3)/2} dt = (1 - (1 - \delta^2)^{(d-1)/2})\,\mathrm{Vol}(\mathcal{I}) \le (d - 1)\delta^2 \mathrm{Vol}(\mathcal{I})$, while each near-normal cap $\{|\omega_0 \pm \hat\nu(y_\pm)| < \delta\} = \{t > 1 - \delta^2/2\}$ has exact measure $(1 - (1 - \delta^2/2)^2)^{(d-1)/2}\mathrm{Vol}(\mathcal{I}) = (\delta^2 - \delta^4/4)^{(d-1)/2}\mathrm{Vol}(\mathcal{I}) < \delta^{d-1}\mathrm{Vol}(\mathcal{I}) \le \delta\,\mathrm{Vol}(\mathcal{I})$. Summing all four excluded caps for $\delta \in (0, 1/8]$ gives $2(d - 1)\delta^2 + 2\delta^{d-1} \le (\frac{d - 1}{4} + 2)\delta = \frac{d + 7}{4}\delta$ (with extra slack in $d = 2$), hence
$$\mathrm{Vol}(K_\delta) \;\ge\; \big(1 - c_1^{\mathrm{geom}}(\Omega)\,\delta\big)\,\mathrm{Vol}(\mathcal{I}), \qquad c_1^{\mathrm{geom}}(\Omega) := \frac{d + 7}{4}.$$

By Blaschke's rolling theorem [Bla56], at every boundary point $y \in \partial\Omega$ the closed ball $B(y - \kappa_{\max}^{-1}\hat\nu(y), \kappa_{\max}^{-1})$ lies inside $\overline{\Omega}$. Applying this to the rolling balls $B_\pm$ at $y_\pm$ gives three explicit geometric lower bounds for every $z \in K_\delta$:

1. *Chord length:* $L := |y_+ - y_-| \ge \max(L_-, L_+) \ge 2\max(\sin\alpha_-, \sin\alpha_+)/\kappa_{\max} \ge 2\delta/\kappa_{\max}$.
2. *Midpoint interior depth:* Let $p_{\mathrm{mid}} := (y_- + y_+)/2$. The chord midpoints $q_- := y_- + (L_-/2)\omega_0 \in B_-$ and $q_+ := y_+ - (L_+/2)\omega_0 \in B_+$ satisfy $\mathrm{dist}(q_\pm, \partial\Omega) \ge \mathrm{dist}(q_\pm, \partial B_\pm) = (1 - \cos\alpha_\pm)/\kappa_{\max} \ge \delta^2/(2\kappa_{\max})$. Since $p_{\mathrm{mid}}$ lies on the segment $[q_-, q_+]$ and $x \mapsto \mathrm{dist}(x, \partial\Omega)$ is concave on the convex set $\Omega$,
   $$\mathrm{dist}(p_{\mathrm{mid}}, \partial\Omega) \;\ge\; \min\!\big(\mathrm{dist}(q_-, \partial\Omega),\; \mathrm{dist}(q_+, \partial\Omega)\big) \;\ge\; \frac{\delta^2}{2\kappa_{\max}}.$$
3. *Phase-space separation of $\kappa(z)$, $z$, and $\kappa^{-1}(z)$:* First, $|\omega_{\mathrm{ref}} - \omega_0| = 2\sin\alpha_- \ge 2\delta$, so $d_{L_0}(\kappa(z), z) \ge 2\delta$. Second, setting $\varepsilon := d_{L_0}(\kappa(z), \kappa^{-1}(z))$, the distance from $y_+$ to the reflected line $L_{\mathrm{ref}}$ satisfies $|y_+ - y_-|\sin\angle(\omega_{\mathrm{ref}}, \omega_0) \le |\eta_{\mathrm{ref}} - \eta_{\mathrm{back}}| + |y_+|\,|\omega_{\mathrm{ref}} - \omega_{\mathrm{back}}| \le 2\varepsilon R_{\max}$. On $K_\delta$, $|\omega_0 + \hat\nu(y_-)|^2 = 2(1 - \sin\alpha_-) \ge \delta^2$ forces $\cos\alpha_- \ge \delta/\sqrt{2}$, while $\sin\angle(\omega_{\mathrm{ref}}, \omega_0) = 2\sin\alpha_-\cos\alpha_-$. Splitting into $\sin\alpha_- \ge 1/2$ (where $|y_+ - y_-|\sin\angle \ge \delta/(\sqrt{2}\kappa_{\max}) \ge \delta^2/(\sqrt{2}\kappa_{\max})$) and $\sin\alpha_- < 1/2$ (where $\cos\alpha_- \ge \sqrt{3}/2$, giving $|y_+ - y_-|\sin\angle \ge 2\sqrt{3}\delta^2/\kappa_{\max}$) yields in all cases
   $$d_{L_0}\big(\kappa(z),\, \kappa^{-1}(z)\big) \;\ge\; \frac{\delta^2}{2\sqrt{2}\,\kappa_{\max} R_{\max}}.$$

These three rolling-ball estimates hold uniformly across the entire transverse core $K_\delta$ and control the geometry of the reflected and shadow beam cutoffs constructed next.

## Step B3: Herglotz Normalization, Mirror-Law Reflected Packet, and Hypothesis (H-GB) {#sec.stepb3}

Fix $z = (\omega_0, \eta_0) \in K_\delta$, and rotate and translate so that $y_- = 0$, $\hat\nu(y_-) = +e_d$, $\omega_0 = (\omega_0', -\sin\alpha_-)$, and $\partial\Omega$ is locally $x_d = h(u) = -\frac{1}{2}\langle W u, u\rangle + O(M_h |u|^3/\rho^3)$ ($h(u) \le 0$). Equip $\partial\Omega$ with the scaled boundary norm $\|v\|_{H^1_k(\partial\Omega)}^2 := \|\nabla_T v\|_{L^2(\partial\Omega)}^2 + k^2 \|v\|_{L^2(\partial\Omega)}^2$.

Define the incoming Herglotz wave of density $\phi \in L^2(S^{d-1})$ with the normalizing factor $(k/(2\pi))^{(d-1)/2}$:
$$v^{\mathrm{in}}(x) := \left(\frac{k}{2\pi}\right)^{\frac{d-1}{2}} \int_{S^{d-1}} e^{i k x\cdot\omega} \phi(\omega)\, d\omega.$$
By stationary phase on $S^{d-1}$ as $r = |x| \to \infty$, the prefactor cancels $(2\pi/(kr))^{(d-1)/2}$ identically:
$$v^{\mathrm{in}}(r\hat x) = r^{-\frac{d-1}{2}}\left(e^{i k r - i\frac{\pi(d-1)}{4}}\phi(\hat x) + e^{-i k r + i\frac{\pi(d-1)}{4}}\phi(-\hat x)\right) + O(r^{-(d+1)/2}).$$
For the scattered solution $u^{\mathrm{sc}}$ ($u^{\mathrm{tot}} = v^{\mathrm{in}} + u^{\mathrm{sc}}$, $u^{\mathrm{tot}}|_{\partial\Omega} = 0$), writing the outgoing far-field pattern of any radiating field $w$ as $w(r\hat x) = r^{-(d-1)/2} e^{ikr} w^\infty(\hat x) + O(r^{-(d+1)/2})$, we obtain
$$u^{\mathrm{sc}, \infty}(\hat x) = e^{-i\frac{\pi(d-1)}{4}}\big(S(k)\phi - \phi\big)(\hat x), \qquad \lim_{R\to\infty}\mathrm{Im}\int_{\partial B_R} \bar w\,\partial_r w\, dS = k\|w^\infty\|_{L^2(S^{d-1})}^2.$$

On $\partial\Omega$ near $y_-$, the Gaussian model of the incoming amplitude in tangential frequency $\zeta = \omega' - \omega_0'$ has quadratic matrix $B = ((R_{\max} + i s_-) Q_0)^{-1}$ ($Q_0 = I + \omega_0'\omega_0'^T/\sin^2\alpha_-$). Multiplication by the quadratic reflection phase $e^{-ik\sin\alpha_-\langle W u, u\rangle}$ shifts $B$ to $B_{\mathrm{ref}} = B + 2i\sin\alpha_- W$ (which obeys $\mathrm{Re}\, B_{\mathrm{ref}}^{-1} \ge \delta^2/(14\kappa_{\max}^2 R_{\max}) > 0$), yielding an exact Gaussian reflected Fourier amplitude $a_{\mathrm{ref}}(\zeta) = c_{\mathrm{ref}}\exp(-\frac{k}{2}\langle B_{\mathrm{ref}}^{-1}\zeta, \zeta\rangle)$ on $\mathbb{R}^{d-1}$. Note that the Fourier transform of a compactly supported boundary chirp is not compactly supported; accordingly, an explicit smooth angular cutoff $\chi_{\mathrm{freq}}(\omega)$ supported in $|\omega - \omega_{\mathrm{ref}}| \le \rho_{\mathrm{freq}}$ is applied after computing the exact Gaussian transform, giving the entire Helmholtz reflected wave
$$v_z^{\mathrm{ref}}(x) := \left(\frac{k}{2\pi}\right)^{\frac{d-1}{2}}\int_{S^{d-1}_+} e^{i k (x - y_-)\cdot\omega}\, \chi_{\mathrm{freq}}(\omega)\, a_{\mathrm{ref}}(\omega)\, \omega_d\, d\omega, \qquad (\Delta + k^2) v_z^{\mathrm{ref}} \equiv 0 \text{ on } \mathbb{R}^d,$$
where $d\omega' = \omega_d\, d\omega$ supplies the positive normal Jacobian factor $\omega_d > 0$. By stationary phase as $|x| \to \infty$, the outgoing sphere density of $v_z^{\mathrm{ref}}$ is therefore
$$f_{\kappa(z)}(\omega) := e^{-i k y_-\cdot\omega}\,\omega_d\,\chi_{\mathrm{freq}}(\omega)\, a_{\mathrm{ref}}(\omega),$$
carrying both the Jacobian factor $\omega_d$ and the translation phase $e^{-ik y_-\cdot\omega}$ encoding the impact parameter of the reflected ray.

To localize the reflected and shadow waves into the exterior without apex singularities in $\overline{\Omega^c}$, one places smooth conic cutoffs $\chi_{\mathrm{ref}}$ and $\chi_{\mathrm{sh}}$ whose apices lie strictly inside $\Omega$ (inside the Blaschke rolling ball $B_-$ and at the interior midpoint $p_{\mathrm{mid}}$, illustrated in Figure 3 together with the Link A Lie-ball ratio) and forms the outgoing error field
$$w_z := u_z^{\mathrm{sc}} - \chi_{\mathrm{ref}} v_z^{\mathrm{ref}} + \chi_{\mathrm{sh}} v_z^{\mathrm{in}}, \qquad g_z := (\Delta + k^2) w_z = -[\Delta, \chi_{\mathrm{ref}}] v_z^{\mathrm{ref}} + [\Delta, \chi_{\mathrm{sh}}] v_z^{\mathrm{in}},$$
whose far-field pattern satisfies the exact identity
$$S(k)\phi_z = f_{\kappa(z)} + e^{i\frac{\pi(d-1)}{4}} w_z^\infty.$$

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig3_scaling_and_beams.pdf}
\caption{Geometric constructions for complex scaling and exterior Gaussian beams. (a) For the blended normal-coordinate deformation $X(x)$ of Section 2.1 on the eccentric ellipse $(1, 0.5)$, the Lie-ball ratio $|x_{\mathrm{im}}|/\mathrm{dist}(x_{\mathrm{re}}, \partial\Omega)$ stays at or below $0.4200$ across the boundary collar $r \le R_1$, the transition band $[R_1, 2R_1]$, and the rotated far field $r \ge 2R_1$, well inside the open Lie-ball threshold $1$. (b) For an exterior ray $z = (\omega_0, \eta_0) \in K_\delta$ hitting $\partial\Omega$ at $y_-$ and exiting at $y_+$, the reflected cone $\chi_{\mathrm{ref}}$ has apex $p_{\mathrm{ref}} \in B_-^\circ \subset \Omega$ inside the Blaschke rolling ball $B_-$, while the shadow cone $\chi_{\mathrm{sh}}$ has apex at the interior midpoint $p_{\mathrm{mid}} \in \Omega$; their directions are separated by at least $2\delta$.}
\end{figure}

*Correction of v1.0.1 transverse-decay and regularity claims.* Along any fixed noncentral direction $\hat x$ in the interior of the incident angular cap $\mathrm{supp}\,\phi_z$, stationary phase gives $v_z^{\mathrm{in}}(t\hat x) = t^{-(d-1)/2} e^{ikt - i\pi(d-1)/4}\phi_z(\hat x) + O(t^{-(d+1)/2})$ as $t \to \infty$, even though the transverse distance from the central ray $L_0$ grows linearly in $t$. Thus a global $O(t^{-M})$ transverse-distance decay claim fails along interior cap directions; rapid nonstationary-phase decay holds only in genuinely nonstationary regions outside the angular cap (such as the lateral cone walls $\mathrm{supp}(\nabla\chi_{\mathrm{sh}})$ and $\mathrm{supp}(\nabla\chi_{\mathrm{ref}})$). Likewise, controlling the boundary Taylor remainder $h(u) - h_2(u)$ beyond cubic order requires either $C^4$ or real-analytic bounds (not merely $C^3$ data $M_1$), and closing the $L^2(\partial\Omega)$ boundary residual and centered-spread overlap estimates for $f_{\kappa(z)}$ with fully explicit constants requires weighted spatial-moment estimates not proved here. In v1.1 we therefore isolate the effective Gaussian-beam scattering-matrix approximation into the following explicit hypothesis.

**Hypothesis (H-GB) (Effective Mirror-Law Gaussian-Beam Approximation).** *For $\delta \in (0, 1/8]$, there exist explicit constants $K_B(\Omega, \delta) \ge 100 d^2 / R_{\max}$ and $C_{\mathrm{GB}}(\Omega, \delta) \ge 1$ depending only on $d$, $\delta$, and the parameters of $\Omega$ such that for every $k \ge K_B(\Omega, \delta)$ and every $z \in K_\delta$ (with $\tilde k := k R_{\max}$), there exists a reflected sphere packet $f_{\kappa(z)} \in L^2(S^{d-1})$ satisfying:*
1. $\|S(k)\phi_z - f_{\kappa(z)}\|_{L^2(S^{d-1})} \le C_{\mathrm{GB}}(\Omega, \delta)\, \tilde k^{-1/2}$ *(via the Morawetz-Rellich DtN bound of Lemma 7 applied to $w_1 = w_z - w_2$ with $w_2 = -G_0^+ * g_z$, together with the outgoing radiation bound on $w_2^\infty$); and*
2. *the pairwise overlaps with the incident packet and time-reversed reflected packet satisfy $|\langle \phi_z, f_{\kappa(z)}\rangle| \le C_{\mathrm{GB}}(\Omega, \delta)\, \tilde k^{-1/2}$, $|\langle J f_{\kappa(Jz)}, f_{\kappa(z)}\rangle| \le C_{\mathrm{GB}}(\Omega, \delta)\, \tilde k^{-1/2}$, and $\|f_{\kappa(z)}\|_{L^2(S^{d-1})} \le 2$.*

## Step B4: Unconditional Large-Argument Nicholson-Watson Hankel Bounds {#sec.stepb4}

Let $G_0^+(k; r) := \frac{i}{4}(k/(2\pi r))^{(d-2)/2} H_{(d-2)/2}^{(1)}(k r)$ be the outgoing fundamental solution of $(-\Delta - k^2) G_0^+ = \delta_0$ on $\mathbb{R}^d$. Notice the sign convention: for any decaying bulk source $g$, the outgoing convolution solving $(\Delta + k^2) w_2 = g$ is
$$w_2(x) := -\int_{\mathbb{R}^d} G_0^+(k; |x - y|)\, g(y)\, dy = -(G_0^+ * g)(x)$$
(correcting the sign $+G_0^+ * g$ printed in v1.0.1). The following large-argument Hankel kernel bounds are proved unconditionally in all dimensions $d \ge 2$.

```{=latex}
\begin{lemma}[Unconditional All-$d$ Large-Argument Hankel Kernel Bounds]\label{lem:6}
```

Let $d \ge 2$, $\nu := (d - 2)/2$, and $t \ge \max(1, 2(\nu + 1))$. Then
$$\big|H_\nu^{(1)}(t)\big| \;<\; \frac{1}{\sqrt{t}}, \qquad \big|(H_\nu^{(1)})'(t)\big| \;\le\; \frac{3}{2\sqrt{t}}.$$
Consequently, whenever $|x - y| \ge R_{\mathrm{sep}}$ with $k R_{\mathrm{sep}} \ge \max(1, 2(\nu + 1))$,
$$\big|G_0^+(k; |x - y|)\big| \;\le\; \frac{k^{(d-3)/2}}{4(2\pi)^{(d-2)/2} |x - y|^{(d-1)/2}}, \qquad \big|\nabla_x G_0^+(k; |x - y|)\big| \;\le\; \frac{k^{(d-1)/2}}{2(2\pi)^{(d-2)/2} |x - y|^{(d-1)/2}}.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-6
label: PROVED
-->

*Proof of Lemma 6.* Substituting $v = 2t\sinh u$ into Nicholson's integral [Wat44, Section 13.73] and using $\mathrm{arsinh}(u) \le u$ gives $2\mu\,\mathrm{arsinh}(v/(2t)) \le (\mu/t) v \le v/2$ for both $\mu = \nu$ and $\mu = \nu + 1$ whenever $t \ge \max(1, 2(\nu + 1))$. Hence
$$t|H_\mu^{(1)}(t)|^2 \;\le\; \frac{4}{\pi^2}\int_0^\infty K_0(v)\cosh\!\left(\frac{v}{2}\right) dv \;=\; \frac{4}{\pi^2}\cdot\frac{\pi}{2\sqrt{1 - 1/4}} \;=\; \frac{4}{\pi\sqrt{3}} \;<\; 1,$$
using the exact identity $\int_0^\infty K_0(v)\cosh(a v)\, dv = \int_0^\infty \frac{du}{1 - a^2 + u^2} = \frac{\pi}{2\sqrt{1 - a^2}}$ ($|a| < 1$). Thus $|H_\nu^{(1)}(t)| < 1/\sqrt{t}$ and $|H_{\nu+1}^{(1)}(t)| < 1/\sqrt{t}$. The Bessel recurrence $(H_\nu^{(1)})'(t) = (\nu/t) H_\nu^{(1)}(t) - H_{\nu+1}^{(1)}(t)$ with $\nu/t \le 1/2$ yields $|(H_\nu^{(1)})'(t)| \le \frac{3}{2\sqrt{t}}$. Substituting $t = k|x - y|$ into $G_0^+(k; r)$ and differentiating in $r$ (using $\frac{d-2}{2 t} + \frac{3}{2} \le 2$) gives the stated kernel bounds. $\square$

## Step B5: Unconditional All-$d$ Morawetz-Rellich DtN Bound and Conditional Closure of Piece B {#sec.stepb5}

The following all-dimension exterior Dirichlet-to-Neumann and pure Rellich-Green Morawetz bound is proved unconditionally for every radiating solution $w_1$ of $(\Delta + k^2) w_1 = g_c$ on $\Omega^c$ with $\mathrm{supp}\, g_c \subset B_{R/2}\setminus\Omega$ (in particular, with $g_c \equiv 0$ when the full exterior source $g_z$ is subtracted via $w_2 = -G_0^+ * g_z$).

```{=latex}
\begin{lemma}[Self-Contained All-$d$ Exterior DtN Inequality and Pure Rellich-Green Morawetz Bound]\label{lem:7}
```

Let $d \ge 2$, $k R \ge 1$, fix the origin $0 \in \Omega$ at the incenter as in Section 1 (so $x\cdot\hat\nu \ge r_{\mathrm{in}}$ and $|x_T| \le R_{\max}$ on $\partial\Omega$), and let $w_1$ be any radiating solution of $(\Delta + k^2) w_1 = g_c$ on $\Omega^c$ with $\mathrm{supp}\, g_c \subset B_{R/2}\setminus\Omega$. Set $D_R := B_R \setminus \Omega$ and
$$I_{\partial B_R}(w_1) := R\int_{\partial B_R}\left(|\partial_r w_1|^2 - |\nabla_T w_1|^2 + k^2|w_1|^2 + \frac{d-1}{R}\mathrm{Re}(\bar w_1\partial_r w_1)\right) dS.$$
Then:

1. (Exact spherical-harmonic exterior inequality in all $d \ge 2$):
   $$I_{\partial B_R}(w_1) - 2 k R\,\mathrm{Im}\int_{\partial B_R} \bar w_1\,\partial_r w_1\, dS \;\le\; 0.$$
2. (Explicit Morawetz DtN bound in all $d \ge 2$):
   $$\frac{1}{2}\int_{D_R}\big(|\nabla w_1|^2 + k^2|w_1|^2\big)\, dx + \frac{r_{\mathrm{in}}}{2}\|\partial_\nu w_1\|_{L^2(\partial\Omega)}^2 \;\le\; \left(R_{\max} + \frac{6 R_{\max}^2}{r_{\mathrm{in}}}\right)\|\nabla_T w_1\|_{L^2(\partial\Omega)}^2 + \left(\frac{6 R^2}{r_{\mathrm{in}}} + \frac{3(d-1)^2}{2 r_{\mathrm{in}} k^2}\right) k^2 \|w_1\|_{L^2(\partial\Omega)}^2 + \left(8 R^2 + \frac{(d-1)^2}{k^2}\right)\|g_c\|_{L^2(D_R)}^2.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-7
label: PROVED
-->

*Proof of Lemma 7.* For Part 1, expand $w_1(r\hat x) = \sum_{\ell=0}^\infty \sum_j c_{\ell, j} r^{-(d-2)/2} H_{\nu_\ell}^{(1)}(k r) Y_{\ell, j}(\hat x)$ outside $B_{R/2}$ in orthonormal spherical harmonics, with $\nu := \nu_\ell = \ell + (d-2)/2$. Notice that $\nu \ge 1/2$ for all modes when $d \ge 3$ and for all $\ell \ge 1$ when $d = 2$; only $(d = 2, \ell = 0)$ has $\nu = 0$. Set $t := k R \ge 1$ and $f_\nu(t) := t^{1/2} H_\nu^{(1)}(t)$, which solves $f_\nu''(t) + (1 - (\nu^2 - 1/4)/t^2) f_\nu(t) = 0$ with exact Wronskian $\mathrm{Im}(\bar f_\nu f_\nu') \equiv 2/\pi$ and limits $|f_\nu(t)|^2 \to 2/\pi$, $|f_\nu'(t)|^2 \to 2/\pi$ as $t \to \infty$. Substituting $r\partial_r w_\ell = c_\ell k^{(d-2)/2} t^{-(d-1)/2}(t f_\nu' - \frac{d-1}{2} f_\nu)$ cancels the cross term $(d-1)\mathrm{Re}(\bar f_\nu t f_\nu')$ identically and reduces the $\ell$-th mode contribution to $I_{\partial B_R} - 2 k R\,\mathrm{Im}\int_{\partial B_R}\bar w_1\partial_r w_1\, dS$ to a positive multiple of
$$Q_\nu(t) := \left(\mathcal{E}_\nu(t) - \frac{4}{\pi}\right) - \frac{d - 1}{2 t^2}|f_\nu(t)|^2, \qquad \mathcal{E}_\nu(t) := |f_\nu'(t)|^2 + \left(1 - \frac{\nu^2 - 1/4}{t^2}\right)|f_\nu(t)|^2.$$
Direct differentiation via the ODE gives $\frac{d}{dt}\mathcal{E}_\nu(t) = \frac{2(\nu^2 - 1/4)}{t^3}|f_\nu(t)|^2$. For every mode with $\nu \ge 1/2$, we have $\nu^2 - 1/4 \ge 0$, so $\mathcal{E}_\nu(t)$ increases to $4/\pi$ as $t \to \infty$; hence $\mathcal{E}_\nu(t) - 4/\pi \le 0$ and $Q_\nu(t) \le -\frac{d-1}{2 t^2}|f_\nu(t)|^2 \le 0$ for all $t > 0$.

For the sole remaining mode $(d = 2, \ell = 0, \nu = 0)$, substitute $v = 2 t\sinh u$ into Nicholson's integral [Wat44, Section 13.73]:
$$|f_\nu(t)|^2 = t|H_\nu^{(1)}(t)|^2 = \frac{4}{\pi^2}\int_0^\infty K_0(v)\,\frac{\cosh\!\big(2\nu\,\mathrm{arsinh}(v/(2t))\big)}{\sqrt{1 + v^2/(4t^2)}}\, dv.$$
From this positive-integrand formula it is immediate that $|f_\nu(t)|^2$ is strictly decreasing in $t$ for $\nu > 1/2$, constant equal to $2/\pi$ for $\nu = 1/2$, and strictly increasing to $2/\pi$ for $\nu = 0$. Integrating $\frac{d}{dt}\mathcal{E}_0(t) = -\frac{1}{2 t^3}|f_0(t)|^2$ from $t$ to $\infty$ and using $|f_0(s)|^2 \le 2/\pi$ yields
$$Q_0(t) = \int_t^\infty \frac{|f_0(s)|^2}{2 s^3}\, ds - \frac{|f_0(t)|^2}{2 t^2} \;\le\; \frac{2/\pi}{4 t^2} - \frac{|f_0(t)|^2}{2 t^2} \;=\; \frac{1/\pi - |f_0(t)|^2}{2 t^2}.$$
Because $|f_0(t)|^2$ is strictly increasing and $|f_0(1)|^2 = J_0(1)^2 + Y_0(1)^2 \approx 0.5933 > 0.3184 > 1/\pi$, we have $Q_0(t) < 0$ for every $t \ge 1$. This establishes Part 1 across all $d \ge 2$ and $k R \ge 1$.

For Part 2, apply the pure Rellich multiplier $2 x\cdot\nabla\bar w_1 + (d - 1)\bar w_1$ (cf. [MRS77]; omitting any $-2ik|x|\bar w_1$ term avoids the dimension-2 sign obstruction of $(d-1)(d-3)/(4r^2)$) to $(\Delta + k^2) w_1 = g_c$ on $D_R$:
$$2\mathrm{Re}\!\left[(\Delta w_1 + k^2 w_1)\left(x\cdot\nabla\bar w_1 + \frac{d-1}{2}\bar w_1\right)\right] = \mathrm{div}\!\Big[2\mathrm{Re}((x\cdot\nabla\bar w_1)\nabla w_1) - x|\nabla w_1|^2 + k^2 x|w_1|^2 + (d-1)\mathrm{Re}(\bar w_1\nabla w_1)\Big] - |\nabla w_1|^2 - k^2|w_1|^2.$$
Integrating over $D_R$ (with $x\cdot\hat\nu \ge r_{\mathrm{in}} > 0$ and $|x_T| \le R_{\max}$ on $\partial\Omega$) and substituting Part 1 together with Green's second identity $2kR\,\mathrm{Im}\int_{\partial B_R}\bar w_1\partial_r w_1\, dS = 2kR(\mathrm{Im}\int_{\partial\Omega}\bar w_1\partial_\nu w_1\, d\sigma + \mathrm{Im}\int_{D_R}\bar w_1 g_c\, dx)$ produces three boundary $\partial_\nu w_1$ cross terms and three bulk $g_c$ cross terms. Applying Cauchy-Schwarz ($ab \le \frac{\varepsilon}{2} a^2 + \frac{1}{2\varepsilon} b^2$) explicitly gives: on $\partial\Omega$, $2|x_T\cdot\nabla_T\bar w_1||\partial_\nu w_1| \le \frac{r_{\mathrm{in}}}{6}|\partial_\nu w_1|^2 + \frac{6 R_{\max}^2}{r_{\mathrm{in}}}|\nabla_T w_1|^2$, $(d-1)|\bar w_1||\partial_\nu w_1| \le \frac{r_{\mathrm{in}}}{6}|\partial_\nu w_1|^2 + \frac{3(d-1)^2}{2 r_{\mathrm{in}}}|w_1|^2$, and $2kR|\bar w_1||\partial_\nu w_1| \le \frac{r_{\mathrm{in}}}{6}|\partial_\nu w_1|^2 + \frac{6 R^2}{r_{\mathrm{in}}} k^2 |w_1|^2$ (total absorption $3 \cdot r_{\mathrm{in}}/6 = r_{\mathrm{in}}/2$); on $D_R$, $2R|g_c||\nabla w_1| \le \frac{1}{4}|\nabla w_1|^2 + 4 R^2|g_c|^2$, $(d-1)|g_c||w_1| \le \frac{1}{4} k^2|w_1|^2 + \frac{(d-1)^2}{k^2}|g_c|^2$, and $2kR|g_c||w_1| \le \frac{1}{4} k^2|w_1|^2 + 4 R^2|g_c|^2$ (leaving $3/4 \ge 1/2$ on $\|\nabla w_1\|^2$, $1/2$ on $k^2\|w_1\|^2$, and $8 R^2 + (d-1)^2/k^2$ on $\|g_c\|^2$). Collecting terms yields Part 2 immediately. $\square$

We now close Part 2 of Theorem 1 conditionally on Hypothesis (H-GB). Let $(J f)(\omega) := \overline{f(-\omega)}$ be antiunitary time-reversal on $L^2(S^{d-1})$. By Helmholtz reciprocity, $S(k)^* = J S(k) J$, and $J\phi_z = \phi_{(-\omega_0, \eta_0)}$ with $Jz \in K_\delta$ by $J$-invariance of $K_\delta$, so $\langle \phi_z, S(k)^2\phi_z\rangle = \langle J S(k)(J\phi_z), S(k)\phi_z\rangle$. Under Hypothesis (H-GB) (for $k \ge K_B(\Omega, \delta) \ge 100 d^2 / R_{\max}$ with $C_{\mathrm{GB}}(\Omega, \delta) \ge 1$, $\|\phi_z\| \le \sqrt{2} < 3/2$, $\|f_{\kappa(z)}\| \le 2$, and $\|S(k)\phi_z - f_{\kappa(z)}\| \le C_{\mathrm{GB}}\tilde k^{-1/2}$), unitarity of $S(k)$ and the Cauchy-Schwarz inequality give:
$$|\langle \phi_z, S(k)\phi_z\rangle| \;\le\; |\langle \phi_z, f_{\kappa(z)}\rangle| + \|\phi_z\|\, C_{\mathrm{GB}}\tilde k^{-1/2} \;\le\; \frac{5}{2} C_{\mathrm{GB}}\,\tilde k^{-1/2},$$
$$|\langle \phi_z, S(k)^2\phi_z\rangle| \;\le\; |\langle J f_{\kappa(Jz)}, f_{\kappa(z)}\rangle| + (\|f_{\kappa(Jz)}\| + \|\phi_z\|)\, C_{\mathrm{GB}}\tilde k^{-1/2} \;\le\; \frac{9}{2} C_{\mathrm{GB}}\,\tilde k^{-1/2}.$$
Separating the $S(k)$ coefficients ($\frac{47}{200} + \frac{3}{25} = \frac{71}{200}$) and $S(k)^2$ coefficients ($\frac{1}{16} + \frac{3}{50} = \frac{49}{400}$, total off-diagonal sum $\frac{191}{400} < \frac{1}{2}$) bounds the off-diagonal contribution in $\langle \phi_z, Q_2^+(k)\phi_z\rangle$ by $(\frac{71}{200}\cdot\frac{5}{2} + \frac{49}{400}\cdot\frac{9}{2}) C_{\mathrm{GB}}\tilde k^{-1/2} = \frac{1151}{800} C_{\mathrm{GB}}\tilde k^{-1/2}$. Dividing $\langle \phi_z, Q_2^+(k)\phi_z\rangle$ by $J_{\tilde k}$ and inserting both the exact ratio bound $\|\phi_z\|^2 / J_{\tilde k} \ge 1 - \frac{1}{2\tilde k^{1/2}}$ and $J_{\tilde k}^{-1} < 4/3$ (valid for all $d \ge 2$ and $\tilde k \ge 100 d^2$ by Step B2) together with $C_{\mathrm{GB}} \ge 1$ yields, uniformly on $K_\delta$,
$$J_{\tilde k}^{-1}\langle \phi_z, Q_2^+(k)\phi_z\rangle \;\ge\; \frac{119}{400} - \left(\frac{119}{800} + \frac{4}{3}\cdot\frac{1151}{800}\right) C_{\mathrm{GB}}(\Omega, \delta)\,\tilde k^{-1/2} \;=\; \frac{119}{400} - \frac{4961}{2400}\, C_{\mathrm{GB}}(\Omega, \delta)\,\tilde k^{-1/2} \;>\; \frac{119}{400} - \frac{9}{4}\, C_{\mathrm{GB}}(\Omega, \delta)\,\tilde k^{-1/2}.$$
Integrating over $K_\delta$ with $4(1 - c_1^{\mathrm{geom}}(\Omega)\delta) B_d(\Omega, k^2) \le c_k \mathrm{Vol}(K_\delta) \le c_k \mathrm{Vol}(\mathcal{I}) = 4 B_d(\Omega, k^2)$ proves Part 2 of Theorem 1 conditionally on Hypothesis (H-GB):
$$\mathrm{Tr}\!\big(Q_2^+(k)\big) \;\ge\; \frac{119}{100}\big(1 - c_1^{\mathrm{geom}}(\Omega)\delta\big)\, B_d(\Omega, k^2) - C_B(\Omega, \delta)\, k^{d - 3/2}, \qquad C_B(\Omega, \delta) := 9\, C_{\mathrm{GB}}(\Omega, \delta)\, R_{\max}^{-1/2}\, b_d\, |\partial\Omega|.$$

# Effective Threshold Assembly of $K_{A,\mathrm{dom}}(\Omega)$ and Conditional $K_0(\Omega)$ {#sec.assembly}

*Proof of Theorem 1.* Part 1 (Piece A) has been proved unconditionally in Section 2, and Part 2 (Piece B) has been proved conditionally on Hypothesis (H-GB) in Section 3. Choose the explicit excision parameter (with $c_1^{\mathrm{geom}}(\Omega) = (d + 7)/4$, giving $\delta_* = 16/357$ in $d = 2$ and $\delta_* = 24/595$ in $d = 3$)
$$\delta_* := \min\!\left(\frac{1}{8},\; \frac{12}{119\, c_1^{\mathrm{geom}}(\Omega)}\right) = \min\!\left(\frac{1}{8},\; \frac{48}{119(d + 7)}\right) \quad \Longrightarrow \quad \frac{119}{100}\big(1 - c_1^{\mathrm{geom}}(\Omega)\delta_*\big) \;\ge\; \frac{107}{100}.$$
Define the unconditional Piece A dominance thresholds allocating $(1/150) B_d(\Omega, k^2)$ to each Piece A remainder term (combined Piece A error budget $1/75$ of $B_d(\Omega, k^2)$):
$$K_{\mathrm{init+exp}}(\Omega) := \left(\frac{150\big(C_{\mathrm{init}}(\Omega) + C_{\mathrm{exp}}(\Omega)\big)}{b_d |\partial\Omega|}\right)^{\frac{1}{d-1}},$$
$$K_{\mathrm{A,err}}(\Omega) := \begin{cases} R_{\max}\left(\dfrac{150\, C_A(\Omega)}{b_2 |\partial\Omega|}\right)^2 & (d = 2,\; \text{using } \log(k R_{\max}) \le (k R_{\max})^{1/2}), \\[8pt] \dfrac{150\, C_A(\Omega)}{b_d |\partial\Omega|} & (d \ge 3), \end{cases}$$
and set the unconditional Piece A threshold
$$K_{A,\mathrm{dom}}(\Omega) := \max\!\Big(10 K_1(\Omega),\;\; K_{\mathrm{init+exp}}(\Omega),\;\; K_{\mathrm{A,err}}(\Omega)\Big).$$
Then unconditionally for every $k \ge K_{A,\mathrm{dom}}(\Omega)$, we have $C_{\mathrm{init}}(\Omega) + C_{\mathrm{exp}}(\Omega) \le \frac{1}{150} B_d(\Omega, k^2)$ and $C_A(\Omega) k^{d-2}(\log(k R_{\max}))^{\mathbf{1}_{d=2}} \le \frac{1}{150} B_d(\Omega, k^2)$, so $s_{\mathrm{ext}}^D(\Omega, k^2) \le W_d(\Omega, k^2) + (1 + 1/75) B_d(\Omega, k^2)$.

Assuming Hypothesis (H-GB) at $\delta_*$ with explicit constants $K_B(\Omega, \delta_*)$ and $C_{\mathrm{GB}}(\Omega, \delta_*)$, define $K_{\mathrm{B,err}}(\Omega) := (1350\, C_{\mathrm{GB}}(\Omega, \delta_*))^2 / R_{\max}$ and
$$K_0(\Omega) := \max\!\Big(K_{A,\mathrm{dom}}(\Omega),\;\; K_B(\Omega, \delta_*),\;\; K_{\mathrm{B,err}}(\Omega)\Big).$$
Then for every $k \ge K_0(\Omega)$, we also have $C_B(\Omega, \delta_*) k^{d - 3/2} \le \frac{1}{150} B_d(\Omega, k^2)$. Combining Parts 1 and 2 with $N_D(\Omega, k^2) \le s_{\mathrm{ext}}^D(\Omega, k^2) - \mathrm{Tr}(Q_2^+(k))$ from Section 3.1 yields
$$N_D(\Omega, k^2) \;\le\; W_d(\Omega, k^2) + \left(1 - \frac{107}{100} + \frac{2}{100}\right) B_d(\Omega, k^2) \;=\; W_d(\Omega, k^2) - \frac{1}{20}\, B_d(\Omega, k^2) \;<\; W_d(\Omega, k^2),$$
which completes the proof of Theorem 1. $\square$

# Formal Verification, Interval Certification, and Numerical Corroboration {#sec.verify}

Four independent layers of computational verification accompany the analytical proof, with clear separation between exact/certified proof-supporting checks and double-precision corroborating evidence.

First, the standalone zero-Mathlib Lean 4 library PolyaEffectiveK0 (Lean v4.36.0, four modules plus an axiom-audit script, 106 proved theorems in total) machine-checks all 44 audited headline algebraic, combinatorial, rational-arithmetic, and five-component max-assembly declarations across OrderedField, MinorantP2, PieceAAlgebra, and MasterAssembly, including circle nonnegativity of $P_2^+$, the Lemma 1 coercivity bound $C_* \le 200$, Link D form coercivity, free-resolvent/cutoff telescoping bounds ($\sin(\pi/8) - 10^{-4} > 3/8$, $9/1024 < 1/32$, $36/6400 + 2/2^{25} < 1/100$), and resolvent factor bounds ($16 \times 2521 = 40336$), Link E binomial/Cauchy/truncation/series bounds ($25/(50e) < 1/5$, $30/(50e) < 1/4$, $40e > e^4$, $50 \times 125/32 < 200$), the Link F Cauchy repeated-integration factorial identity, the Piece B off-diagonal sum ($191/400 < 1/2$), explicit $c_1^{\mathrm{geom}} = (d+7)/4$ excision and Morawetz closure bounds, the net boundary coefficient identity ($-1/20$), the conditional master theorems for both the single-point PDE hypothesis record and the five-component maximum assembly, and constructive non-vacuity witnesses for both records over the exact rational model `ExactRat`. An independent kernel audit via leanchecker exits with code 0, confirming standard kernel axioms only (propext, Quot.sound, Classical.choice, or none), zero sorry, and zero native_decide. As stated in Remark 4, all analytic PDE and spectral estimates remain on paper in Sections 2 and 3; exact module and declaration names are listed in Section 7 and the Lean README.

Second, the zero-float exact-rational Python verifier independently certifies all five algebraic gates using exact rational arithmetic, including the 4096-subinterval proof that $g(t) = t/(2\pi) - P_2^+(t/(2\pi)) > 1003/10^6 > 0.001$ on $[0.1, 2\pi]$ and $g'(t) > 0.1$ on $[0, 0.1]$, exact Lemma 1 bounds ($C_{1a} < 165 \le 200$, $C_{1b} < 178 \le 200$, Region 2/3 resolvent $< 2.19 \le 200$), exact Link D/E/F inequalities ($\sin(\pi/8) - 10^{-4} > 3/8$, $36/6400 + 2/2^{25} < 1/100$, $25/(50e) < 1/5$, $30/(50e) < 1/4$, $40e > e^4$, $\omega_{\mathrm{top}}/\alpha_- > 0.31 > c_{\mathrm{hm}} = 0.0476$), Piece B excision and Morawetz bounds ($\delta_*(d=2) = 16/357$, $\delta_*(d=3) = 24/595$), and the net assembly identity $1 - 107/100 + 1/50 = -1/20$.

Third, a standalone zero-libm, zero-FMA ISO C99 outward-rounded IEEE-754 interval certifier, compiled with strict rounding flags (`-frounding-math`, `-fno-fast-math`, `-ffp-contract=off`, `-mno-fma`, `-fno-builtin`) and no `-lm` link flag (verified via `readelf -d` to link `libc.so.6` only, via `objdump -d` to emit zero FMA instructions, and to produce byte-identical stdout SHA-256 digests at `-O0`, `-O2`, and `-O1 -fsanitize=undefined`), independently certifies all five gates in outward-rounded bit-level interval arithmetic. In particular, rather than accepting unverified hand-entered domain constants, Gate 5 self-certifies rigorous outward-rounded enclosures for all ten geometric and analyticity parameters of all six benchmark bodies directly from their defining equations (Table 2), and propagates those certified enclosures through the repaired v1.1 Fermi-coordinate Piece A formulas to obtain certified upper bounds on $\log_{10} K_{A,\mathrm{dom}}'(\Omega)$ (Table 3):

- *2D unit disk and 3D unit ball:* Exact metric and curvature parameters ($M_1 = M_2 = 0$); on the polydisk $|u_j| < \rho = 1/2$, the graph $h(u) = \sqrt{1 - \sum u_j^2} - 1$ satisfies $|h(u)| \le 1 - \sqrt{3/4} < 0.1340$ ($d = 2$) and $|h(u)| \le 1 - \sqrt{1/2} < 0.2929$ ($d = 3$).
- *2D ellipses $(1, 0.7)$ and $(1, 0.5)$:* Exact area $\pi b$, inradius $r_{\mathrm{in}} = b$, circumradius $R_{\max} = 1$, curvatures $\kappa_{\min} = b$ and $\kappa_{\max} = 1/b^2$; perimeter certified via the 40-term Gauss-Kummer series with geometric tail; $M_1$, $M_2$, and the quadratic graph analyticity bound $M_h$ on $|u| \le \rho$ ($\rho = 0.30$ and $0.20$) certified over a 256-cell interval cover of $[0, \pi/2]$.
- *2D quartic oval $\{x^4 + y^4 + \frac{1}{2}(x^2 + y^2) < 1\}$:* Exact polar equation $A(\theta) r^4 + \frac{1}{2} r^2 = 1$ with $A(\theta) = 1 - \frac{1}{2}\sin^2(2\theta) \in [1/2, 1]$, giving exact $r_{\mathrm{in}} = \sqrt{(\sqrt{17} - 1)/4} \ge 0.8836$ (at $\theta = 0$) and exact $R_{\max} = 1$ (at $\theta = \pi/4$); volume, perimeter, $\kappa_{\min}$, $\kappa_{\max}$, $M_1$, $M_2$, and $\min |\nabla F| = 3$ certified over a 1024-cell interval cover of the fundamental octant $[0, \pi/4]$, and $(\rho = 0.15, M_h = 0.25)$ certified via Rouché's theorem since the nonlinear Taylor remainder on $|u| \le \rho, |h| = M_h$ ($r_2 = \rho^2 + M_h^2 = 0.085$) obeys $\frac{13}{2} r_2 + 4 r_2^{3/2} + r_2^2 < 0.659 < 0.75 \le (\min |\nabla F|) M_h$.
- *3D triaxial ellipsoid $(1, 0.8, 0.6)$:* Exact volume $\frac{4\pi}{3}abc$, $r_{\mathrm{in}} = \kappa_{\min} = 3/5$, $R_{\max} = 1$, $\kappa_{\max} = 25/9$; surface area certified over a $64 \times 64$ octant interval grid. Writing $\partial\Omega = \{y^T Q y = 1\}$ with $Q = \mathrm{diag}(1, 25/16, 25/9)$, $g := \|Qy\|^{-1} \in [3/5, 1]$, $N = gQy$, and $\alpha(u) := u^T Q N$ ($|\alpha(u)| \le (\frac{25}{9} - 1)/2 = \frac{8}{9}$ for unit tangent $u$), the Codazzi-Weingarten identity $(\nabla_u \mathrm{II})(v, w) = -g\sum_{\mathrm{cyc}}\mathrm{II}(v, w)\alpha(u)$ yields $M_1 \le 3\cdot\frac{25}{9}\cdot\frac{8}{9} = \frac{200}{27} < 7.41$, and one further covariant differentiation (using $|D_z g| \le \frac{8}{9}$ and $|(\nabla_z\alpha)(u)| \le 2(\frac{25}{9})^2$) yields $M_2 \le 4 M_1\cdot\frac{8}{9} + 6(\frac{25}{9})^3 = \frac{12550}{81} < 154.94$. On the polydisk $|u_1|, |u_2| \le \rho = 0.15$, the local graph satisfies $A h^2 + 2(1 + B_1(u)) h + C(u) = 0$ with $0 < A \le 25/9$, $|B_1(u)| \le \beta := \frac{8}{9}\sqrt{2}\rho < 0.189 < 1/2$ (so $\mathrm{Re}((1 + B_1)^2) \ge (1 - \beta)^2$), and $|C(u)| \le \frac{25}{9}\cdot 2\rho^2$, yielding $M_h \le 0.0913$ (conservatively displayed as $0.092$ at three decimal places in Table 2).

Fourth, two double-precision numerical corroboration programs (evidence only, not part of the proof) test the key analytical inequalities directly. The independent `-lm` ISO C99 Hankel-Morawetz program (compiled at `-O0` and `-O2` with FMA disabled and verified zero FMA and byte-identical unoptimized versus optimized output) corroborates: (i) the Lemma 1 coercivity ratio across $x \in [x_0, 100]$ (minimum ratio $2.164784 \ge 1$; also interval-certified across $512$ cells in Gate 2 of the zero-libm C99 certifier with minimum lower bound $2.1469 > 1$); (ii) the Lemma 7 boundary functional $Q_\nu(t) \le 0$ and Watson monotonicity across 9,191 checks covering $d \in \{2, 3, 4, 5, 6, 8, 10\}$, $\ell = 0$ to $12$, and $t \in [1, 100]$ (maximum Wronskian error $3.060 \times 10^{-15}$, $\max Q_\nu = -1.592 \times 10^{-5} \le 0$, $\min_{t \ge 1} |f_0(t)|^2 = 0.593317 > 1/\pi$); and (iii) the Lemma 6 Hankel bounds $\max \sqrt{t}|H_\nu^{(1)}(t)| = 0.842462 < 1 < 2$ and $\max \sqrt{t}|(H_\nu^{(1)})'(t)| = 0.829539 < 3/2 < 3$ across $\nu = 0$ to $8$ for $t \ge \max(1, 2(\nu + 1))$.

The companion Python geometry script corroborates the mirror-law (double curvature phase) $O(k^{-1/2})$ boundary residual decay against the $O(1)$ stall of naive single-phase reflection on the $C^3$-perturbed convex graph $h(u) = -0.35 u^2 + 0.25 u^3$, verifies the Link A Lie-ball containment ratio ($0.4200$ on the 2D ellipse $(1, 0.5)$ and $0.4209$ on the 3D triaxial ellipsoid $(1, 0.8, 0.6)$, both strictly below $0.45 < 1$), and corroborates the quartic-oval and 3D-ellipsoid quadrature integrals strictly inside the C99 intervals. Table 1 records the archived mirror-law versus single-phase residuals, Table 2 lists the self-certified geometric parameters, and Table 3 lists the repaired v1.1 unconditional Fermi-coordinate Piece A thresholds $\log_{10} K_{A,\mathrm{dom}}'(\Omega)$ across all six benchmark bodies.

| Wavenumber $k$ | Mirror-law $\|w_z\|_{L^2(\partial\Omega)}$ | $k^{1/2}\|w_z\|_{L^2(\partial\Omega)}$ | Single-phase $\|w_z\|_{L^2(\partial\Omega)}$ |
|---:|---:|---:|---:|
| 40 | 0.46398 | 2.9344 | 0.52360 |
| 80 | 0.26425 | 2.3635 | 0.42690 |
| 160 | 0.18977 | 2.4004 | 0.41605 |
| 320 | 0.13691 | 2.4491 | 0.41211 |

: Mirror-law (double curvature phase) versus naive single-phase Gaussian-beam boundary residuals on the $C^3$-perturbed convex graph $h(u) = -0.35 u^2 + 0.25 u^3$.

Across an eightfold wavenumber increase from $k = 40$ to $k = 320$, the mirror-law boundary residual decays by a factor of $0.2951$ (consistent with, and slightly faster than, the asymptotic inverse-square-root scaling $0.3536$), whereas naive single-phase cancellation stalls near $0.4121$. Turning from the beam-residual check to the full domain thresholds, Table 2 records the outward-rounded geometric and analyticity parameter bounds certified directly by Gate 5 of the zero-libm C99 certifier.

| Body | $|\Omega|$ | $|\partial\Omega|$ | $r_{\mathrm{in}}$ | $\kappa_{\min}$ | $\kappa_{\max}$ | $M_1$ | $M_2$ | $\rho$ | $M_h$ |
|------------------|-----:|------:|-----:|-----:|-----:|-----:|------:|----:|-----:|
| 2D unit disk | 3.142 | 6.283 | 1.000 | 1.000 | 1.000 | 0.00 | 0.00 | 0.50 | 0.134 |
| 2D ell. $(1, 0.7)$ | 2.200 | 5.382 | 0.700 | 0.700 | 2.041 | 2.16 | 13.01 | 0.30 | 0.101 |
| 2D ell. $(1, 0.5)$ | 1.571 | 4.844 | 0.500 | 0.500 | 4.000 | 10.74 | 144.02 | 0.20 | 0.095 |
| 2D quartic oval | 2.764 | 5.974 | 0.883 | 0.274 | 2.346 | 5.40 | 52.85 | 0.15 | 0.250 |
| 3D unit ball | 4.189 | 12.566 | 1.000 | 1.000 | 1.000 | 0.00 | 0.00 | 0.50 | 0.293 |
| 3D ellipsoid | 2.011 | 7.760 | 0.600 | 0.600 | 2.778 | 7.41 | 154.94 | 0.15 | 0.092 |

: Conservative geometric and real-analyticity parameter bounds (upper bounds for $|\Omega|, \kappa_{\max}, M_1, M_2, M_h$; lower bounds for $|\partial\Omega|, r_{\mathrm{in}}, \kappa_{\min}$; exact $\rho$ and $R_{\max} = 1$ for all six bodies), self-certified directly from the defining equations by Gate 5 of the standalone zero-libm C99 interval certifier (quartic oval $\{x^4 + y^4 + 0.5(x^2 + y^2) < 1\}$; 3D ellipsoid semi-axes $(1, 0.8, 0.6)$; full four-decimal outward intervals archived in the companion results directory).

Table 3 reports the certified v1.1 outward-rounded upper bounds for the three unconditional Fermi-coordinate Piece A component thresholds ($\log_{10}$ of $10 K_1'$, $K_{\mathrm{init+exp}}'$, and $K_{\mathrm{A,err}}'$) together with the certified unconditional Piece A dominance threshold $\log_{10} K_{A,\mathrm{dom}}'(\Omega) = \max(10 K_1', K_{\mathrm{init+exp}}', K_{\mathrm{A,err}}')$ across the six benchmark bodies (certified byte-identically at `-O0 == -O2 == UBSan` with zero `libm` and zero FMA in `results/certify_effective_k0_c99.txt`). Under Hypothesis (H-GB), the combined threshold is $K_0(\Omega) = \max(K_{A,\mathrm{dom}}'(\Omega), K_B(\Omega, \delta_*), K_{\mathrm{B,err}}(\Omega))$.

| Test body | $d$ | $10 K_1'$ | $K_{\mathrm{init+exp}}'$ | $K_{\mathrm{A,err}}'$ | Certified $\log_{10} K_{A,\mathrm{dom}}'$ |
|--------------------|---:|------:|----------:|-------:|---------:|
| 2D unit disk | 2 | 10.25 | 148.13 | 38.27 | **148.1316** |
| 2D ellipse $(1, 0.7)$ | 2 | 10.49 | 152.20 | 38.76 | **152.1953** |
| 2D ellipse $(1, 0.5)$ | 2 | 10.71 | 155.88 | 39.20 | **155.8766** |
| 2D quartic oval | 2 | 11.09 | 162.23 | 39.96 | **162.2259** |
| 3D unit ball | 3 | 11.28 | 101.88 | 21.89 | **101.8798** |
| 3D ellipsoid | 3 | 11.80 | 106.87 | 22.44 | **106.8655** |

: Base-10 logarithms of the repaired v1.1 Fermi-coordinate unconditional Piece A component thresholds ($10 K_1'$, $K_{\mathrm{init+exp}}'$, $K_{\mathrm{A,err}}'$) and certified upper bound $\log_{10} K_{A,\mathrm{dom}}'(\Omega)$ across the six benchmark bodies of Table 2, certified in outward-rounded IEEE-754 interval arithmetic by Gate 5 of `code/certify_effective_k0_c99.c` (`-O0 == -O2 == UBSan`, `libc.so.6` only, `FMA=0`; interval widths $< 10^{-8}$ for the disk, ellipses, and ball; $3 \times 10^{-4}$ for the quartic oval; $1.2 \times 10^{-2}$ for the 3D ellipsoid).

Figure 4 plots the log-log mirror-law corroboration against the single-phase stall together with the archived v1.0.1 five-component scale comparison (showing the relative dominance of the stretched-exponential Piece A tail; the repaired v1.1 unconditional Piece A thresholds are given in Table 3 above).

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig4_beams_and_k0_bodies.pdf}
\caption{Numerical corroboration of mirror-law beam cancellation and component-scale comparison. (a) On the $C^3$-perturbed convex graph $h(u) = -0.35 u^2 + 0.25 u^3$, the mirror-law reflected beam (teal circles) decays at the analytical $k^{-1/2}$ slope (dotted reference), whereas single-phase cancellation (crimson squares) stalls at $O(1)$. (b) Archived v1.0.1 five-component scale comparison illustrating the dominance of the stretched-exponential Piece A tail; the repaired v1.1 unconditional Fermi-coordinate Piece A thresholds $\log_{10} K_{A,\mathrm{dom}}'(\Omega)$ are certified in Table 3.}
\end{figure}

Across all six benchmark bodies, the Piece A stretched-exponential tail $K_{\mathrm{init+exp}}'$ governs $K_{A,\mathrm{dom}}'(\Omega)$ and sits $80$ to $122$ orders of magnitude above $K_{\mathrm{A,err}}'$ and $10 K_1'$. The drop in $\log_{10} K_{A,\mathrm{dom}}'(\Omega)$ from $d = 2$ ($148.13$ to $162.23$) to $d = 3$ ($101.88$ to $106.87$) arises because both dimensions share the same resolvent order $m = 2$, so the governing exponent $(3d + 2m)/(d - 1)$ on $c_{\mathrm{net}}(\Omega)^{-1}$ inside $K_{\mathrm{init+exp}}'(\Omega)$ drops from $10$ in two dimensions to $6.5$ in three dimensions.

# Concluding remarks {#sec.concluding}

For every bounded open strictly convex domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) with real-analytic boundary $\partial\Omega \in C^\omega$ and positive lower principal curvature $\kappa_{\min} > 0$, Theorem 1(1) establishes unconditionally a fully expanded, zero-compactness high-frequency exterior scattering-phase upper bound (Piece A) with explicit Fermi-coordinate constants and certified dominance threshold $K_{A,\mathrm{dom}}'(\Omega)$. Steps B1, B2, Lemma 6, and Lemma 7 establish unconditionally the positive trace-class minorant $\mathrm{Tr}(Q_2^+(k))$, the coherent-state resolution and Blaschke rolling-ball separation, the large-argument Nicholson-Watson Hankel bounds, and the all-dimension Morawetz-Rellich Dirichlet-to-Neumann inequality. Conditional on Hypothesis (H-GB) (effective mirror-law Gaussian-beam far-field and overlap estimates), Theorem 1(2)-(3) yields an effective high-frequency threshold $K_0(\Omega)$ above which $N_D(\Omega, k^2) \le W_d(\Omega, k^2) - (1/20) B_d(\Omega, k^2) < W_d(\Omega, k^2)$. Closing Hypothesis (H-GB) unconditionally with fully explicit constants, extending Piece A beyond the Gevrey-$s < 3/2$ barrier, and obtaining an analogous effective threshold for the Neumann Pólya inequality all remain open.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/polya-effective-k0-real-analytic-convex (DOI: 10.5281/zenodo.25463532). Table 4 summarizes the four directories of the companion archive.

| Directory | Contents |
|------------|--------------------------------------------------------------------------|
| `code/` | Zero-float exact-rational verifier (`verify_effective_k0_constants_exact.py`), standalone zero-`libm` outward-rounded C99 interval certifier (`certify_effective_k0_c99.c`, `libc.so.6` only, `FMA=0`, `-O0 == -O2`), independent `-lm` C99 Hankel/Morawetz corroboration (`verify_effective_k0_hankel_morawetz.c`, `FMA=0`, `-O0 == -O2`), build-and-parity script (`build_and_verify.sh`, `c99_build_check.log`), 2D/3D geometry and beam corroboration (`verify_effective_k0_geometries.py`), deterministic SHA-256 and Lean audit crosscheck (`crosscheck_results.py`), and vector figure generator (`make_figures.py`). |
| `results/` | Archived outputs from the exact-rational verifier, zero-`libm` C99 interval certifier, `-lm` C99 Hankel/Morawetz corroborator, 2D/3D geometry corroborator, build-parity log, and crosscheck run, together with `SHA256SUMS.txt`. |
| `lean/` | Standalone zero-Mathlib Lean 4 (`v4.36.0`) package `PolyaEffectiveK0` (`OrderedField.lean`, `MinorantP2.lean`, `PieceAAlgebra.lean`, `MasterAssembly.lean`, `AxiomsCheck.lean`), `README.md`, `axioms_check.txt` (44/44 audited headline declarations, standard kernel axioms only, zero `sorry`), and `leanchecker.txt` (exit code 0). |
| `intro/` | Plain-language companion introduction and vector figures. |

: Layout of the companion code, C99 interval certifier, Lean 4 algebraic formalization, and archived verification outputs.

Full reproduction commands for the C99 build-and-parity script, the exact-rational and SHA-256 crosscheck scripts, and the standalone Lean 4 build, axiom check, and kernel check are recorded in the repository `README.md`.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to the authors of the foundational scattering, complex-scaling, and spectral-geometry literature cited below, especially R. Melrose, J. Sjöstrand, M. Zworski, C. S. Morawetz, J. Ralston, D. Robert, and J. D. Vaaler, whose methods underlie the effective constructions developed here.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, Lean formalization, checks, figures, literature search, and drafting.

# References {#sec.references .unnumbered}

[BK62] M. Sh. Birman, M. G. Krein, "On the theory of wave operators and scattering operators", Dokl. Akad. Nauk SSSR 144 (1962), 475-478.

[Bla56] W. Blaschke, "Kreis und Kugel", 2nd ed., Walter de Gruyter, Berlin, 1956.

[CT73] J. M. Combes, L. Thomas, "Asymptotic behaviour of eigenfunctions for multiparticle Schrödinger operators", Comm. Math. Phys. 34 (1973), 251-270. https://doi.org/10.1007/BF01646473

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169. https://doi.org/10.1007/s00222-023-01198-1

[Ivr80] V. Ja. Ivrii, "Second term of the spectral asymptotic expansion of the Laplace-Beltrami operator on manifolds with boundary", Funct. Anal. Appl. 14 (1980), 98-106. https://doi.org/10.1007/BF01086550

[JK78] A. Jensen, T. Kato, "Asymptotic behavior of the scattering phase for exterior domains", Comm. Partial Differential Equations 3 (1978), 1165-1195.

[Mel88] R. B. Melrose, "Weyl asymptotics for the phase in obstacle scattering", Comm. Partial Differential Equations 13 (1988), 1431-1439. https://doi.org/10.1080/03605308808820582

[MRS77] C. S. Morawetz, J. V. Ralston, W. A. Strauss, "Decay of solutions of the wave equation outside nontrapping obstacles", Comm. Pure Appl. Math. 30 (1977), 447-508. https://doi.org/10.1002/cpa.3160300405

[MS78] R. B. Melrose, J. Sjöstrand, "Singularities of boundary value problems. I", Comm. Pure Appl. Math. 31 (1978), 593-617. https://doi.org/10.1002/cpa.3160310504

[Nev70] R. Nevanlinna, "Analytic Functions", Grundlehren der mathematischen Wissenschaften 162, Springer, Berlin, 1970.

[Per26e] M. Perreault, "Asymptotic Dirichlet Pólya Inequality for Strictly Convex Domains in All Dimensions via Exterior Scattering and Vaaler Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25422489

[Per26f] M. Perreault, "Asymptotic Dirichlet Pólya Bounds for Smooth Convex and Large-Shadow Exterior-Nontrapping Domains via Positive-Operator Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25428329

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[PP82] V. Petkov, G. Popov, "Asymptotic behaviour of the scattering phase for non-trapping obstacles", Ann. Inst. Fourier (Grenoble) 32 (1982), 111-149. https://doi.org/10.5802/aif.882

[Ral82] J. Ralston, "Gaussian beams and the propagation of singularities", in: Studies in Partial Differential Equations, MAA Studies in Mathematics 23, Mathematical Association of America, Washington, D.C., 1982, 206-248.

[Rob92] D. Robert, "Asymptotique de la phase de diffusion à haute énergie pour des perturbations du second ordre du laplacien", Ann. Sci. École Norm. Sup. (4) 25 (1992), 107-134.

[Rob94] D. Robert, "Relative time-delay for perturbations of elliptic operators and semiclassical asymptotics", J. Funct. Anal. 126 (1994), 36-82. https://doi.org/10.1006/jfan.1994.1141

[Sim05] B. Simon, "Trace Ideals and Their Applications", 2nd ed., Mathematical Surveys and Monographs 120, AMS, Providence, RI, 2005.

[SjZ91] J. Sjöstrand, M. Zworski, "Complex scaling and the distribution of scattering poles", J. Amer. Math. Soc. 4 (1991), 729-769. https://doi.org/10.1090/S0894-0347-1991-1115789-9

[SV97] Yu. Safarov, D. Vassiliev, "The Asymptotic Distribution of Eigenvalues of Partial Differential Operators", Translations of Mathematical Monographs 155, AMS, Providence, RI, 1997.

[TW26a] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Wat44] G. N. Watson, "A Treatise on the Theory of Bessel Functions", 2nd ed., Cambridge University Press, Cambridge, 1944.

[Yaf92] D. R. Yafaev, "Mathematical Scattering Theory: General Theory", Translations of Mathematical Monographs 105, AMS, Providence, RI, 1992.
