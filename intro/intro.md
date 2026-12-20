---
title: "Counting Vibrations of Real-Analytic Convex Drums Above an Effective High-Frequency Threshold"
description: "A plain-language companion introduction to An Effective High-Frequency Threshold for the Dirichlet Polya Inequality on Real-Analytic Strictly Convex Domains in All Dimensions."
author: "Michaël Perreault"
date: "2026-12-20"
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
header_title: "Effective Dirichlet Pólya threshold: introduction"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** This companion introduction to the research paper *An Effective High-Frequency Threshold for the Dirichlet Pólya Inequality on Real-Analytic Strictly Convex Domains in All Dimensions* explains how to turn an abstract high-frequency eigenvalue inequality into a fully expanded, zero-compactness threshold $K_0(\Omega)$. For a clamped ($d$-dimensional) strictly convex acoustic cavity $\Omega$ whose boundary is real-analytic, Pólya's conjecture predicts that the number of resonant frequencies up to $k^2$ never exceeds the Weyl volume benchmark $W_d(\Omega, k^2)$. Earlier high-frequency proofs for general convex bodies in three and higher dimensions rely on compactness or microlocal remainder bounds that guarantee some finite cutoff $K_0(\Omega)$ exists without saying how it depends on the domain. By combining an exact inside-outside spectral duality [Per26e] with two zero-compactness arguments (normal-coordinate complex scaling with Nevanlinna's Two-Constants theorem on the exterior scattering phase, and mirror-law coherent-state beams with an all-dimension Morawetz-Hankel energy bound on a positive trigonometric minorant), the paper constructs $K_0(\Omega)$ as an explicit maximum of five fully expanded component thresholds from ten geometric and analyticity parameters of $\Omega$. Above $K_0(\Omega)$, the count stays below $W_d(\Omega, k^2)$ by at least $(1/20) B_d(\Omega, k^2)$. Evaluating all ten geometric parameters and all five components in outward-rounded IEEE-754 interval arithmetic yields certified complete upper bounds $\log_{10} K_0(\Omega) \approx 85.5$ to $141.4$ on benchmark ovals and ellipsoids, confirming that $K_0(\Omega)$ is a genuine fully computable theoretical threshold rather than a small numerical cutoff, and the real-analytic regularity requirement meets a sharp barrier at Gevrey index $s = 3/2$.

**Keywords.** Pólya's conjecture; Dirichlet eigenvalues; Weyl law; effective threshold; real-analytic convex domains; exterior scattering; complex scaling; Lean 4.

*Version 1.0.1, 2026-12-20. DOI: [10.5281/zenodo.25463532](https://doi.org/10.5281/zenodo.25463532). This text is licensed under CC BY 4.0.*

# From "eventually true" to an explicit number {#sec.why}

Imagine a $d$-dimensional cavity $\Omega$ with a clamped outer wall, like a drumhead in two dimensions or a rigid acoustic chamber in three dimensions. Its resonant squared frequencies $0 < \lambda_1 < \lambda_2 \le \cdots$ are the eigenvalues of the Dirichlet Laplacian, and $N_D(\Omega, k^2)$ counts how many lie at or below $k^2$. At high pitch, this count tracks the Weyl volume term $W_d(\Omega, k^2) = \omega_d |\Omega| (2\pi)^{-d} k^d$, and Pólya's 1954 conjecture [Pol54] asks whether $N_D(\Omega, k^2) \le W_d(\Omega, k^2)$ holds at every frequency $k > 0$.

Pólya's inequality is known for all frequencies on balls in every dimension [FLPS23] and on all simply connected planar regions [TW26a]. For general smooth convex cavities in three and higher dimensions, recent work [Per26e, Per26f] proved the strict inequality $N_D(\Omega, k^2) < W_d(\Omega, k^2)$ for all sufficiently high frequencies $k \ge K_0(\Omega)$ without assuming Ivrii's open periodic-billiard conjecture [Ivr80, SV97]. Yet those proofs, like classical scattering-phase asymptotics [PP82, Mel88, Rob94], inherit non-effective error terms: they establish that some finite threshold $K_0(\Omega)$ exists, but they cannot produce an explicit formula for $K_0(\Omega)$ from the shape of $\Omega$.

The companion research paper closes that gap for every bounded strictly convex domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) whose boundary is real-analytic ($\partial\Omega \in C^\omega$). Given ten concrete measurements of the cavity (volume $|\Omega|$, surface area $|\partial\Omega|$, inradius $r_{\mathrm{in}}$, circumradius $R_{\max}$, minimum and maximum principal curvatures $\kappa_{\min}$ and $\kappa_{\max}$, two curvature-derivative bounds $M_1$ and $M_2$, and the uniform real-analyticity radius and height $(\rho, M_h)$), the theorem constructs an effective (zero-compactness) threshold $K_0(\Omega)$ such that
$$N_D(\Omega, k^2) \;\le\; W_d(\Omega, k^2) - \frac{1}{20}\, B_d(\Omega, k^2) \;<\; W_d(\Omega, k^2) \qquad \forall k \ge K_0(\Omega),$$
where $B_d(\Omega, k^2) = b_d |\partial\Omega| k^{d-1}$ is the Weyl boundary term.

# Stepping outside the drum: two complementary halves {#sec.twopieces}

The proof begins from the exact Dirichlet inside-outside duality of [Per26e]: the interior eigenvalue count equals the continuous exterior scattering phase $s_{\mathrm{ext}}^D(\Omega, k^2)$ minus a non-negative sawtooth sum over the exterior scattering eigenphases. Replacing the sawtooth by an explicit non-negative degree-2 trigonometric polynomial $P_2^+$ [Per26f] with mean $119/400$ ($4\bar P_2^+ = 119/100 = 1.19$) turns the problem into a two-sided inequality:
$$N_D(\Omega, k^2) \;\le\; s_{\mathrm{ext}}^D(\Omega, k^2) - \mathrm{Tr}\!\big(Q_2^+(k)\big).$$
To prove an explicit negative boundary surplus $-(1/20) B_d$, the proof separates cleanly into two effective halves:

- *Piece A (upper bound on the exterior phase):* Show explicitly that $s_{\mathrm{ext}}^D(\Omega, k^2) \le W_d + B_d + \text{explicit error}$ above $10 K_1(\Omega)$.
- *Piece B (lower bound on the positive operator):* Show explicitly that $\mathrm{Tr}(Q_2^+(k)) \ge (107/100) B_d - \text{explicit error}$ above $K_B(\Omega, \delta_*)$.

Once $k \ge K_0(\Omega)$ makes the combined explicit errors sit below $(2/100) B_d$, subtracting Piece B from Piece A leaves $1 - 107/100 + 2/100 = -1/20$ times $B_d$, guaranteeing strict Pólya with a concrete safety margin.

## Piece A: complex scaling and the real-analytic barrier {#sec.piecea}

Why are classical high-frequency scattering-phase remainders non-effective? Standard proofs trace waves in the time domain near glancing rays along $\partial\Omega$, using microlocal parametrices whose error constants are never computed explicitly. Piece A sidesteps time-domain glancing parametrix theory completely by deforming the exterior $\Omega^c$ into $\mathbb{C}^d$ along the outward normals, rotating rays by $\theta = \pi/8$ while keeping $\partial\Omega$ fixed.

On this deformed operator $P_\theta$, a ten-line energy and Poincaré argument proves an explicit cubic resonance-free wedge below the positive real axis of depth $\alpha_- = \frac{1}{2} c_* \kappa_{\min}^{2/3} k^{-2/3}$ ($c_* = 3/4000$) with the concrete resolvent bound $\|(P_\theta - z^2)^{-1}\| \le 200\,\kappa_{\min}^{-2/3} |z|^{-4/3}$. High in the complex plane (the elliptic top sector $W_k^{\mathrm{top}}$), real-analyticity of $\partial\Omega$ allows a fixed-$k$ Schatten-class Combes-Thomas expansion truncated at order $N \propto k$ to approximate the resolvent trace up to an exponential error $\exp(-c_{\mathrm{an}} k)$. Nevanlinna's Two-Constants theorem then pulls that exponential accuracy down across the wedge $W_k^{\mathrm{interp}}$ to the real frequency $z = k + i0$.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig1_wedge_two_constants.pdf}
\caption{How Piece A controls the exterior scattering phase without compactness. (a) Inside the spectral wedge $W_k^{\mathrm{full}}$, the resolvent trace is approximated to exponential precision in the elliptic top sector $W_k^{\mathrm{top}}$ (teal) and bounded polynomially across the interpolation wedge $W_k^{\mathrm{interp}}$ down to angle $-\alpha_-$. Integrating along the red circular arc from the negative-energy point $\tau_0 = -k^2$ removes all real polynomial integration constants automatically. (b) Because the harmonic measure of the top edge scales as $k^{-2/3}$, a boundary of Gevrey regularity $s$ produces net decay $\exp(-c_{\mathrm{net}} k^{1/s - 2/3})$, which succeeds for real-analytic domains ($s = 1$, exponent $1/3$) and hits a sharp wall at $s = 3/2$.}
\end{figure}

Figure 1 also explains why real-analyticity is essential to this mechanism. Across a wedge of angular thickness $\alpha_- \asymp k^{-2/3}$, the harmonic measure of the elliptic top edge is proportional to $k^{-2/3}$. Multiplying an analytic error exponent $-c_{\mathrm{an}} k$ by $k^{-2/3}$ leaves a genuine stretched-exponential decay $\exp(-c_{\mathrm{net}} k^{1/3})$. For a Gevrey-$s$ boundary with $s \ge 3/2$ (and in particular for a general $C^\infty$ boundary), the product $k^{1/s} \cdot k^{-2/3} = k^{1/s - 2/3}$ no longer grows with $k$, so the Two-Constants bridge closes precisely at $s = 3/2$. Integrating the derivative bound from $10 K_1(\Omega)$ upward using an explicit Brownian heat-trace bound at $k_0 = 10 K_1(\Omega)$ finishes Piece A with zero unknown constants.

## Piece B: mirror beams, shadow cones, and an all-dimension energy bound {#sec.pieceb}

Piece B requires only $C^3$ boundary smoothness and works identically in every dimension $d \ge 2$. Because $Q_2^+(k) \ge 0$, expanding its trace over an explicit family of coherent-state wavepackets $\phi_z$ lets us discard grazing and near-normal rays safely, keeping a transverse core $K_\delta$ that still captures more than $107/119$ of the total boundary measure.

For each incoming beam hitting $\partial\Omega$ at $y_-$ and exiting at $y_+$, we construct two explicit companion beams: a mirror-law reflected Gaussian beam leaving $y_-$ (carrying twice the quadratic boundary curvature phase so that reflection cancels the incoming wave on $\partial\Omega$ to order $k^{-1/2}$) and a shadow beam behind $y_+$. Two smooth angular cones whose tips lie strictly inside $\Omega$ (one inside the Blaschke rolling ball $B_-$, the other at the interior chord midpoint $p_{\mathrm{mid}}$) isolate the reflected and shadow beams cleanly, as shown in Figure 2.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig3_scaling_and_beams.pdf}
\caption{Geometric ingredients of both halves. (a) Under the blended normal-coordinate complex scaling of Piece A, the imaginary-to-distance ratio stays near $\tan(\pi/8) \approx 0.414$ (maximum $0.4200$ on the eccentric ellipse $(1, 0.5)$), safely inside the open Lie-ball limit $1$. (b) In Piece B, placing the reflected cone apex $p_{\mathrm{ref}}$ inside the Blaschke rolling ball $B_-$ and the shadow cone apex at the interior midpoint $p_{\mathrm{mid}}$ keeps both cutoff gradients away from the beam axes and ensures the cones are disjoint in the far field.}
\end{figure}

Outside a large sphere $B_{R_0}$, the smooth cone walls produce a tiny non-compact tail $g_\infty$ that decays like $|x|^{-(3d+14)}$ via non-stationary phase and is absorbed explicitly by the free outgoing resolvent $w_2 = R_0^+(k) g_\infty$. On the remaining compact-source error $w_1$, a pure Rellich multiplier combined with a self-contained all-dimension Nicholson-Watson Hankel boundary inequality bounds the exterior normal derivative directly in every dimension $d \ge 2$ (including the delicate $\nu = 0$ mode in $d = 2$). Green's identity then closes the far-field beam error at $O(k^{-1/2})$, proving $\mathrm{Tr}(Q_2^+(k)) \ge (107/100) B_d - C_B k^{d - 3/2}$.

# What the threshold numbers look like and what Lean checks {#sec.numbers}

Honest quantitative reporting matters as much as the proof itself. Self-certifying all ten geometric parameters and evaluating all five fully expanded component thresholds ($10 K_1$, $K_B$, $K_{\mathrm{init+exp}}$, $K_{\mathrm{A,err}}$, and $K_{\mathrm{B,err}}$) on six concrete real-analytic strictly convex domains (the 2D unit disk, two 2D ellipses, a 2D quartic oval, the 3D unit ball, and a 3D triaxial ellipsoid) confirms that every single constant is finite and explicitly computable, while showing that the complete certified upper bound $\log_{10} K_0(\Omega) = \max(\text{all 5})$ lies between $85.5$ (for the 3D unit ball) and $141.4$ (for the 2D quartic oval), governed by the stretched-exponential tail $K_{\mathrm{init+exp}}$. Figure 3 shows both the numerically corroborated $k^{-1/2}$ decay of the mirror-law beam residual (versus the $O(1)$ stall of naive single-phase reflection) and all five component thresholds together with the complete upper bound $\log_{10} K_0(\Omega)$ across all six benchmark domains.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig4_beams_and_k0_bodies.pdf}
\caption{Numerical corroboration of the mirror-law beam decay and complete five-component threshold magnitudes. (a) On a $C^3$-perturbed convex boundary graph, the double-curvature-phase mirror law decays cleanly along the $k^{-1/2}$ slope across $k = 40$ to $320$, whereas single-phase reflection stalls at $O(1)$. (b) All five fully expanded component thresholds ($10 K_1$, $K_{\mathrm{B,err}}$, $K_{\mathrm{A,err}}$, $K_B$, and the governing stretched-exponential tail $K_{\mathrm{init+exp}}$) and the complete certified upper bound $\log_{10} K_0(\Omega)$ across six 2D and 3D real-analytic strictly convex test bodies: every threshold is finite and explicitly computable, though far too large for direct numerical eigenvalue enumeration.}
\end{figure}

The accompanying verification archive separates exact proof support from numerical corroboration cleanly. A standalone zero-Mathlib Lean 4 library (PolyaEffectiveK0, 44 audited headline declarations out of 106 library theorems, kernel check passed with standard axioms only and zero sorry) machine-checks the algebraic, combinatorial, rational-arithmetic, and five-component maximum assembly leading to the conditional master theorems (with constructive exact-rational non-vacuity witnesses), while all analytic PDE, complex-scaling, and scattering steps are proved on paper in the main manuscript. A zero-float exact-rational Python script independently certifies the minorant inequality $P_2^+(x) \le \{x\}$ and all rational constant bounds, a standalone zero-`libm`, zero-FMA C99 interval certifier (`libc.so.6` only, byte-identical `-O0 == -O2`) self-certifies all geometric parameters, algebraic gates, and complete five-component upper bounds on the six benchmark bodies, and an independent `-lm` ISO C99 program corroborates the Hankel-Morawetz boundary inequality across 9,191 checks in dimensions $d = 2$ through $10$.

# Concluding remarks {#sec.concluding}

By replacing every compactness and non-effective microlocal step with explicit complex scaling, fixed-frequency Combes-Thomas telescoping, Two-Constants interpolation, mirror-law Gaussian beams, and an all-dimension Rellich-Hankel energy bound, the companion paper constructs an effective (zero-compactness) high-frequency threshold $K_0(\Omega)$ for the Dirichlet Pólya inequality on general real-analytic strictly convex domains in all dimensions $d \ge 2$. The result is strictly high-frequency and theoretical in magnitude, and the real-analytic boundary assumption reflects the sharp Gevrey $s = 3/2$ limit of the Two-Constants wedge argument.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# References {#sec.references .unnumbered}

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169. https://doi.org/10.1007/s00222-023-01198-1

[Ivr80] V. Ja. Ivrii, "Second term of the spectral asymptotic expansion of the Laplace-Beltrami operator on manifolds with boundary", Funct. Anal. Appl. 14 (1980), 98-106. https://doi.org/10.1007/BF01086550

[Mel88] R. B. Melrose, "Weyl asymptotics for the phase in obstacle scattering", Comm. Partial Differential Equations 13 (1988), 1431-1439. https://doi.org/10.1080/03605308808820582

[Per26e] M. Perreault, "Asymptotic Dirichlet Pólya Inequality for Strictly Convex Domains in All Dimensions via Exterior Scattering and Vaaler Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25422489

[Per26f] M. Perreault, "Asymptotic Dirichlet Pólya Bounds for Smooth Convex and Large-Shadow Exterior-Nontrapping Domains via Positive-Operator Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25428329

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[PP82] V. Petkov, G. Popov, "Asymptotic behaviour of the scattering phase for non-trapping obstacles", Ann. Inst. Fourier (Grenoble) 32 (1982), 111-149. https://doi.org/10.5802/aif.882

[Rob94] D. Robert, "Relative time-delay for perturbations of elliptic operators and semiclassical asymptotics", J. Funct. Anal. 126 (1994), 36-82. https://doi.org/10.1006/jfan.1994.1141

[SV97] Yu. Safarov, D. Vassiliev, "The Asymptotic Distribution of Eigenvalues of Partial Differential Operators", Translations of Mathematical Monographs 155, AMS, Providence, RI, 1997.

[TW26a] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139
