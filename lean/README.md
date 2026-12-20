# Standalone Lean 4 Algebraic Formalization (`PolyaEffectiveK0`)

Toolchain: `leanprover/lean4:v4.36.0` (standalone, zero Mathlib dependencies).

## Scope and Trust Boundary

This Lean 4 library machine-checks **strictly the algebraic, combinatorial, and rational-arithmetic assembly** of the proof in `paper.md`:

- `PolyaEffectiveK0/OrderedField.lean`: standalone `OrderedField` typeclass, exact rational field `ExactRat`, and cross-multiplication / positivity lemmas.
- `PolyaEffectiveK0/MinorantP2.lean`: exact Fourier coefficients, mean $\bar P_2^+ = 119/400$ ($4\bar P_2^+ = 119/100$), operator coefficient sum, and strict positivity of the trigonometric minorant $P_2^+$ on $S^1$.
- `PolyaEffectiveK0/PieceAAlgebra.lean`: exact rational coercivity constants for Lemma 1 ($16/\pi + 128/\pi^2 < 19$, Subcase 1a coefficient $< 1/3$, Subcase 1b coefficient $< 1/8$, $C_* < 200$, Region 2/3 bound $< 2.19 < 200$), Link D form coercivity, free-resolvent/cutoff telescoping bounds ($\sin(\pi/8) - 10^{-4} > 3/8$, $9/1024 < 1/32$, $36/6400 + 2/2^{25} < 1/100$), and resolvent multiplier bounds ($16 \times 2521 = 40336$), Link E combinatorial binomial inequalities, Cauchy disk and full-wedge ratios ($25/(50e) < 1/5$, $30/(50e) < 1/4$), truncation margin ($40e > e^4$), geometric series bound ($50 \times 125/32 < 200$), elliptic sector inclusion $\operatorname{Re}(w^2) \ge 9/16 > 1/6$, and Link F Cauchy repeated-integration factorial identity $(m - 1)(m - 2)! = (m - 1)!$ together with positivity of the Two-Constants decay prefactor.
- `PolyaEffectiveK0/MasterAssembly.lean`: exact rational Piece B geometry and Morawetz closure bounds, off-diagonal $Q_2^+$ coefficient sum $191/400 < 1/2$, explicit excision bound $c_1^{\mathrm{geom}} = (d+7)/4$ for all $d \ge 2$ (including $\delta_*(d=2) = 16/357$ and $\delta_*(d=3) = 24/595$), excision margin $(119/100)(1 - c_1\delta) \ge 107/100$, three-part error budget $3 \times (1/150) = 2/100$, net boundary coefficient $1 - 107/100 + 2/100 = -1/20$, the conditional master theorem `theorem_effective_k0_dirichlet_polya` parameterized by `EffectiveK0PDEHypotheses`, the complete five-component threshold assembly `theorem_five_component_dirichlet_polya` (`max5` of $10 K_1, K_B, K_{\mathrm{init+exp}}, K_{\mathrm{A,err}}, K_{\mathrm{B,err}}$), and constructive non-vacuity witnesses `concrete_rat_consistency_witness` and `concrete_five_component_rat_witness` over `ExactRat`.

**What is NOT formalized in Lean:** All PDE, spectral, complex-scaling, Schatten-class Combes-Thomas, Nevanlinna Two-Constants, Birman-Krein, Gaussian-beam, non-stationary-phase, and Morawetz-Rellich / Hankel-DtN analytic steps are proved analytically in `paper.md` (with the exact inside-outside duality identity imported from Perreault 2026, `doi:10.5281/zenodo.25422489`) and enter Lean explicitly as fields of `EffectiveK0PDEHypotheses` and `FiveComponentAssembly`.

## Reproduction

```bash
cd lean
lake clean && lake build
lake env lean AxiomsCheck.lean
ulimit -s unlimited && lake env leanchecker PolyaEffectiveK0
```

Archived verification records: `axioms_check.txt` (44/44 audited headline declarations out of 106 library theorems, standard kernel axioms only, zero `sorry`, zero `native_decide`) and `leanchecker.txt` (exit code `0`).
