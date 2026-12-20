/-
  PolyaEffectiveK0/MasterAssembly.lean
  Piece B geometric-constant inequalities, five-component K_0(Omega) max threshold
  assembly, and the conditional master theorems `theorem_effective_k0_dirichlet_polya`
  and `theorem_five_component_dirichlet_polya` combining Piece A and Piece B
  with full explicit disclosure of all PDE/operator hypotheses discharged in paper.md.
-/
import PolyaEffectiveK0.OrderedField
import PolyaEffectiveK0.MinorantP2
import PolyaEffectiveK0.PieceAAlgebra

namespace PolyaEffectiveK0

/-! ### Part 1: Piece B Exact Rational Geometry & Closure Checks -/

/-- On transition slab s in [delta^2/(2*kmax), 3*delta^2/(4*kmax)] with delta <= 1/8,
    2 - (3/4)*delta^2 > (140/100)^2, 3/4 < (87/100)^2, and ((140-87)/100)^2 / 2 > (1/4)^2. -/
theorem piece_b_n11_slab_separation :
    (2 * 256 * 10000 - 3 * 10000 > 140 * 140 * 256) ∧
    (3 * 10000 < 87 * 87 * 4) ∧
    (53 * 53 * 16 > 100 * 100 * 2) := by
  decide

/-- Shadow cutoff sphere radius sqrt(2) * (1/8) < 1/2 (using sqrt(2) < 14142136/10^7). -/
theorem piece_b_n17_cutoff_inside_omega :
    14142136 * 1 * 2 < 10000000 * 8 := by
  decide

/-- Separation lower bound constant check: (2*sqrt(3))^2 * 2 = 24 > 1. -/
theorem piece_b_n10_case2_margin :
    4 * 3 * 2 > 1 := by
  decide

/-- Piece B explicit d=2 and d=3 excision parameters:
    12/(119*(9/4)) = 16/357 < 1/8 and 12/(119*(10/4)) = 24/595 < 1/8. -/
theorem piece_b_delta_star_d2_d3 :
    (12 * 4 * 357 = 16 * 119 * 9) ∧
    (16 * 8 < 357) ∧
    (12 * 4 * 595 = 24 * 119 * 10) ∧
    (24 * 8 < 595) := by
  decide

/-- Piece B Morawetz-Rellich / Green closure rational bounds:
    sqrt(80)*256 < 2300 and sqrt(5000) < 72. -/
theorem piece_b_morawetz_closure_constants :
    (80 * 256 * 256 < 2300 * 2300) ∧
    (5000 < 72 * 72) := by
  decide

/-! ### Part 2: Master Combination Algebra & Five-Component Threshold Assembly -/

section MasterAssembly

variable {R : Type} [OrderedField R]

/-- Exact sum of off-diagonal Q_2^+ coefficients: 47/200 + 1/16 + 3/25 + 3/50 = 191/400 < 1/2. -/
theorem piece_b_q2_offdiag_sum_lt_half :
    (ofRatF 47 200 : R) + ofRatF 1 16 + ofRatF 3 25 + ofRatF 3 50 = ofRatF 191 400 ∧
    (ofRatF 191 400 : R) ≤ ofRatF 1 2 := by
  constructor
  · rw [ofRatF_add (by omega) (by omega), ofRatF_add (by omega) (by omega),
        ofRatF_add (by omega) (by omega)]
    exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
  · exact ofRatF_le_of_cross (by omega) (by omega) (by decide)

/-- Explicit excision measure bound for all d >= 2 and 0 <= delta <= 1/8:
    2 * (d - 1) * delta + 2 <= (d + 7) / 4. -/
theorem piece_b_c1_geom_bound (d : Nat) (hd : 2 ≤ d) {delta : R}
    (hdelta : delta ≤ ofRatF 1 8) :
    ofNatF 2 * ofNatF (d - 1) * delta + ofNatF 2 ≤ ofRatF (d + 7) 4 := by
  have h2d : (0 : R) ≤ ofNatF 2 * ofNatF (d - 1) :=
    OrderedField.mul_nonneg (ofNatF_nonneg 2) (ofNatF_nonneg (d - 1))
  have h1 := add_le_add_right (mul_le_mul_of_nonneg_left hdelta h2d) (ofNatF 2)
  have heq : (ofNatF 2 : R) * ofNatF (d - 1) * ofRatF 1 8 + ofNatF 2 = ofRatF (d + 7) 4 := by
    rw [← ofNatF_mul, ← ofRatF_one (2 * (d - 1)), ← ofRatF_one 2,
        ofRatF_mul (by omega) (by omega), ofRatF_add (by omega) (by omega)]
    apply ofRatF_eq_of_cross (by omega) (by omega)
    omega
  rw [heq] at h1
  exact h1

/-- Piece B excision margin: if c1 * delta <= 12/119, then (119/100)*(1 - c1*delta) >= 107/100. -/
theorem piece_b_excision_margin {c1 delta : R}
    (hdelta : c1 * delta ≤ ofRatF 12 119) :
    ofRatF 107 100 ≤ ofRatF 119 100 * (1 - c1 * delta) := by
  have h1 : (1 : R) - ofRatF 12 119 ≤ 1 - c1 * delta :=
    sub_le_sub (OrderedField.le_refl 1) hdelta
  have h2 := mul_le_mul_of_nonneg_left h1 (ofRatF_nonneg 119 99)
  have hcalc : (ofRatF 119 100 : R) * (1 - ofRatF 12 119) = ofRatF 107 100 := by
    have hone : (1 : R) = ofRatF 119 119 := by
      rw [one_eq_ofRatF]; exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
    have hsub : (1 : R) - ofRatF 12 119 = ofRatF 107 119 := by
      have hadd : (ofRatF 107 119 : R) + ofRatF 12 119 = 1 := by
        rw [ofRatF_add (by omega) (by omega), hone]
        exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
      rw [← hadd, sub_eq_add_neg, OrderedField.add_assoc, add_right_neg, add_zero]
    rw [hsub, ofRatF_mul (by omega) (by omega)]
    exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
  rw [hcalc] at h2
  exact h2

/-- Exact budget sum: 1/150 + 1/150 + 1/150 = 2/100. -/
theorem error_budget_three_parts :
    (ofRatF 1 150 : R) + ofRatF 1 150 + ofRatF 1 150 = ofRatF 2 100 := by
  rw [ofRatF_add (by omega) (by omega), ofRatF_add (by omega) (by omega)]
  exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)

/-- Net boundary coefficient identity: 1 - 107/100 + 2/100 = -(1/20). -/
theorem net_boundary_coeff_identity :
    (1 : R) - ofRatF 107 100 + ofRatF 2 100 = -(ofRatF 1 20) := by
  have h : (1 : R) + ofRatF 2 100 + ofRatF 1 20 = ofRatF 107 100 := by
    rw [one_eq_ofRatF, ofRatF_add (by omega) (by omega), ofRatF_add (by omega) (by omega)]
    exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
  have h1 : (1 : R) - ofRatF 107 100 + ofRatF 2 100 + ofRatF 1 20 = 0 := by
    rw [sub_eq_add_neg, OrderedField.add_assoc 1 (-(ofRatF 107 100)) (ofRatF 2 100),
        OrderedField.add_comm (-(ofRatF 107 100)) (ofRatF 2 100),
        ← OrderedField.add_assoc 1 (ofRatF 2 100) (-(ofRatF 107 100)),
        OrderedField.add_assoc (1 + ofRatF 2 100) (-(ofRatF 107 100)) (ofRatF 1 20),
        OrderedField.add_comm (-(ofRatF 107 100)) (ofRatF 1 20),
        ← OrderedField.add_assoc (1 + ofRatF 2 100) (ofRatF 1 20) (-(ofRatF 107 100)),
        h, add_right_neg]
  rw [OrderedField.add_comm] at h1
  exact (neg_eq_of_add_eq_zero h1).symm

/--
  Explicit PDE/operator hypotheses discharged analytically in `paper.md`
  for a real-analytic strictly convex body Omega in R^d (d >= 2) at wavenumber k >= K_0(Omega).
-/
structure EffectiveK0PDEHypotheses (R : Type) [OrderedField R] where
  N_D : R
  W_d : R
  B_d : R
  s_ext : R
  tr_Q2 : R
  E_init : R
  E_A : R
  E_exp : R
  E_B : R
  c1_geom : R
  delta : R
  /-- Positive Weyl boundary term B_d(Omega, k^2) > 0. -/
  B_d_pos : (0 : R) < B_d
  /-- Exact inside-outside duality [Per26e] + Q_2^+ minorant (MinorantP2). -/
  duality_minorant : N_D ≤ s_ext - tr_Q2
  /-- Piece A upper bound (Links A to G, paper.md Section 2). -/
  piece_a_upper : s_ext ≤ W_d + B_d + E_init + E_A + E_exp
  /-- Piece B lower bound (Steps B1 to B5, paper.md Section 3). -/
  piece_b_lower : ofRatF 119 100 * (1 - c1_geom * delta) * B_d - E_B ≤ tr_Q2
  /-- Explicit excision choice delta <= 12 / (119 * c1_geom). -/
  delta_excision : c1_geom * delta ≤ ofRatF 12 119
  /-- Dominance of init + stretched-exponential tail for k >= K_0(Omega). -/
  dom_init_exp : E_init + E_exp ≤ ofRatF 1 150 * B_d
  /-- Dominance of Piece A lower-order error for k >= K_0(Omega). -/
  dom_err_a : E_A ≤ ofRatF 1 150 * B_d
  /-- Dominance of Piece B lower-order error for k >= K_0(Omega). -/
  dom_err_b : E_B ≤ ofRatF 1 150 * B_d

/-- Conditional Master Theorem (Two-Term Effective Margin): N_D <= W_d - (1/20) * B_d. -/
theorem theorem_effective_k0_dirichlet_polya_two_term (H : EffectiveK0PDEHypotheses R) :
    H.N_D ≤ H.W_d - ofRatF 1 20 * H.B_d := by
  have hBd_nonneg : (0 : R) ≤ H.B_d := (OrderedField.lt_iff_le_not_le _ _).mp H.B_d_pos |>.1
  have h107 : ofRatF 107 100 * H.B_d - H.E_B ≤ H.tr_Q2 := by
    have hm := mul_le_mul_of_nonneg_right (piece_b_excision_margin H.delta_excision) hBd_nonneg
    exact OrderedField.le_trans (sub_le_sub hm (OrderedField.le_refl H.E_B)) H.piece_b_lower
  have hcomb : H.N_D ≤ (H.W_d + H.B_d + H.E_init + H.E_A + H.E_exp) - (ofRatF 107 100 * H.B_d - H.E_B) :=
    OrderedField.le_trans H.duality_minorant (sub_le_sub H.piece_a_upper h107)
  have herr : (H.E_init + H.E_exp) + H.E_A + H.E_B ≤ ofRatF 2 100 * H.B_d := by
    have hsum := add_le_add (add_le_add H.dom_init_exp H.dom_err_a) H.dom_err_b
    rw [← right_distrib, ← right_distrib, error_budget_three_parts] at hsum
    exact hsum
  have hrearr : (H.W_d + H.B_d + H.E_init + H.E_A + H.E_exp) - (ofRatF 107 100 * H.B_d - H.E_B) =
      H.W_d + (H.B_d - ofRatF 107 100 * H.B_d) + ((H.E_init + H.E_exp) + H.E_A + H.E_B) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    let w := H.W_d; let b := H.B_d; let ei := H.E_init; let ea := H.E_A; let ee := H.E_exp
    let mb := -(ofRatF 107 100 * H.B_d); let eb := H.E_B
    have h1 : w + b + ei + ea + ee = (w + b) + ((ei + ee) + ea) := by
      rw [OrderedField.add_assoc (w + b) ei ea, OrderedField.add_assoc (w + b) (ei + ea) ee,
          OrderedField.add_assoc ei ea ee, OrderedField.add_comm ea ee, ← OrderedField.add_assoc ei ee ea]
    rw [h1]
    calc (w + b) + ((ei + ee) + ea) + (mb + eb)
        = (w + b) + (mb + (((ei + ee) + ea) + eb)) := by
          rw [OrderedField.add_assoc (w + b), add_left_comm ((ei + ee) + ea) mb eb]
      _ = ((w + b) + mb) + (((ei + ee) + ea) + eb) := by
          rw [← OrderedField.add_assoc]
      _ = (w + (b + mb)) + ((ei + ee) + ea + eb) := by
          rw [OrderedField.add_assoc w b mb]
  rw [hrearr] at hcomb
  have hstep : H.N_D ≤ H.W_d + (H.B_d - ofRatF 107 100 * H.B_d) + ofRatF 2 100 * H.B_d :=
    OrderedField.le_trans hcomb (OrderedField.add_le_add_left _ _ _ herr)
  have hsimp : H.W_d + (H.B_d - ofRatF 107 100 * H.B_d) + ofRatF 2 100 * H.B_d =
      H.W_d - ofRatF 1 20 * H.B_d := by
    rw [OrderedField.add_assoc, sub_eq_add_neg H.B_d, sub_eq_add_neg H.W_d]
    have hfac : H.B_d + -(ofRatF 107 100 * H.B_d) + ofRatF 2 100 * H.B_d =
        ((1 : R) - ofRatF 107 100 + ofRatF 2 100) * H.B_d := by
      rw [right_distrib, sub_eq_add_neg, right_distrib, OrderedField.one_mul, neg_mul]
    rw [hfac, net_boundary_coeff_identity, neg_mul]
  rw [hsimp] at hstep
  exact hstep

/-- Conditional Master Theorem (Strict Dirichlet Polya): N_D(Omega, k^2) < W_d(Omega, k^2) for all k >= K_0(Omega). -/
theorem theorem_effective_k0_dirichlet_polya (H : EffectiveK0PDEHypotheses R) :
    H.N_D < H.W_d := by
  have htwo := theorem_effective_k0_dirichlet_polya_two_term H
  have hmargin : (0 : R) < ofRatF 1 20 * H.B_d := mul_pos (ofRatF_pos 0 19) H.B_d_pos
  have hlt : H.W_d - ofRatF 1 20 * H.B_d < H.W_d := by
    have h1 := add_lt_add_left hmargin (H.W_d - ofRatF 1 20 * H.B_d)
    rw [add_zero, sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero] at h1
    exact h1
  exact lt_of_le_of_lt htwo hlt

/-! ### Part 3: Five-Component Threshold Maximum Assembly (Section 4) -/

/-- Classical binary maximum on any OrderedField. -/
noncomputable def max2 (a b : R) : R :=
  if Classical.propDecidable (a ≤ b) |>.decide then b else a

/-- Classical five-component maximum matching K_0(Omega) = max(10K_1, K_B, K_{init+exp}, K_{A,err}, K_{B,err}). -/
noncomputable def max5 (k1 k2 k3 k4 k5 : R) : R :=
  max2 k1 (max2 k2 (max2 k3 (max2 k4 k5)))

theorem le_max2_left (a b : R) : a ≤ max2 a b := by
  unfold max2
  by_cases h : a ≤ b
  · simp [h]
  · simp [h]; exact OrderedField.le_refl a

theorem le_max2_right (a b : R) : b ≤ max2 a b := by
  unfold max2
  by_cases h : a ≤ b
  · simp [h]; exact OrderedField.le_refl b
  · simp [h]
    exact (OrderedField.le_total a b).resolve_left h

theorem max5_ge_all (k1 k2 k3 k4 k5 : R) :
    k1 ≤ max5 k1 k2 k3 k4 k5 ∧
    k2 ≤ max5 k1 k2 k3 k4 k5 ∧
    k3 ≤ max5 k1 k2 k3 k4 k5 ∧
    k4 ≤ max5 k1 k2 k3 k4 k5 ∧
    k5 ≤ max5 k1 k2 k3 k4 k5 := by
  unfold max5
  refine ⟨le_max2_left _ _, ?_, ?_, ?_, ?_⟩
  · exact OrderedField.le_trans (le_max2_left _ _) (le_max2_right _ _)
  · exact OrderedField.le_trans (le_max2_left _ _)
      (OrderedField.le_trans (le_max2_right _ _) (le_max2_right _ _))
  · exact OrderedField.le_trans (le_max2_left _ _)
      (OrderedField.le_trans (le_max2_right _ _)
        (OrderedField.le_trans (le_max2_right _ _) (le_max2_right _ _)))
  · exact OrderedField.le_trans (le_max2_right _ _)
      (OrderedField.le_trans (le_max2_right _ _)
        (OrderedField.le_trans (le_max2_right _ _) (le_max2_right _ _)))

/-- Five-component threshold assembly structure: packages the five explicit component thresholds
    (10K_1, K_B, K_{init+exp}, K_{A,err}, K_{B,err}) and their k-dependent analytic consequences. -/
structure FiveComponentAssembly (R : Type) [OrderedField R] where
  K_10K1 : R
  K_B : R
  K_init_exp : R
  K_A_err : R
  K_B_err : R
  c1_geom : R
  delta : R
  delta_excision : c1_geom * delta ≤ ofRatF 12 119
  N_D : R → R
  W_d : R → R
  B_d : R → R
  s_ext : R → R
  tr_Q2 : R → R
  E_init : R → R
  E_A : R → R
  E_exp : R → R
  E_B : R → R
  B_d_pos : ∀ k, K_10K1 ≤ k → (0 : R) < B_d k
  duality_minorant : ∀ k, N_D k ≤ s_ext k - tr_Q2 k
  piece_a_holds : ∀ k, K_10K1 ≤ k → s_ext k ≤ W_d k + B_d k + E_init k + E_A k + E_exp k
  piece_b_holds : ∀ k, K_B ≤ k → ofRatF 119 100 * (1 - c1_geom * delta) * B_d k - E_B k ≤ tr_Q2 k
  init_exp_dom : ∀ k, K_init_exp ≤ k → E_init k + E_exp k ≤ ofRatF 1 150 * B_d k
  a_err_dom : ∀ k, K_A_err ≤ k → E_A k ≤ ofRatF 1 150 * B_d k
  b_err_dom : ∀ k, K_B_err ≤ k → E_B k ≤ ofRatF 1 150 * B_d k

/-- Complete five-component effective threshold assembly theorem:
    for every k >= K_0 := max5(10K_1, K_B, K_{init+exp}, K_{A,err}, K_{B,err}),
    both the two-term margin N_D(k) <= W_d(k) - (1/20) B_d(k) and strict Polya N_D(k) < W_d(k) hold. -/
theorem theorem_five_component_dirichlet_polya (A : FiveComponentAssembly R) (k : R)
    (hk : max5 A.K_10K1 A.K_B A.K_init_exp A.K_A_err A.K_B_err ≤ k) :
    A.N_D k ≤ A.W_d k - ofRatF 1 20 * A.B_d k ∧ A.N_D k < A.W_d k := by
  have ⟨h1, h2, h3, h4, h5⟩ := max5_ge_all A.K_10K1 A.K_B A.K_init_exp A.K_A_err A.K_B_err
  let H : EffectiveK0PDEHypotheses R := {
    N_D := A.N_D k
    W_d := A.W_d k
    B_d := A.B_d k
    s_ext := A.s_ext k
    tr_Q2 := A.tr_Q2 k
    E_init := A.E_init k
    E_A := A.E_A k
    E_exp := A.E_exp k
    E_B := A.E_B k
    c1_geom := A.c1_geom
    delta := A.delta
    B_d_pos := A.B_d_pos k (OrderedField.le_trans h1 hk)
    duality_minorant := A.duality_minorant k
    piece_a_upper := A.piece_a_holds k (OrderedField.le_trans h1 hk)
    piece_b_lower := A.piece_b_holds k (OrderedField.le_trans h2 hk)
    delta_excision := A.delta_excision
    dom_init_exp := A.init_exp_dom k (OrderedField.le_trans h3 hk)
    dom_err_a := A.a_err_dom k (OrderedField.le_trans h4 hk)
    dom_err_b := A.b_err_dom k (OrderedField.le_trans h5 hk)
  }
  exact ⟨theorem_effective_k0_dirichlet_polya_two_term H, theorem_effective_k0_dirichlet_polya H⟩

/-- Generic consistency witness showing all 8 hypotheses of EffectiveK0PDEHypotheses are mutually satisfiable. -/
theorem concrete_field_consistency_witness :
    ∃ H : EffectiveK0PDEHypotheses R, H.N_D < H.W_d := by
  let H : EffectiveK0PDEHypotheses R := {
    N_D := ofNatF 9
    W_d := ofNatF 10
    B_d := 1
    s_ext := ofNatF 11
    tr_Q2 := ofRatF 107 100
    E_init := 0
    E_A := 0
    E_exp := 0
    E_B := 0
    c1_geom := 1
    delta := ofRatF 12 119
    B_d_pos := zero_lt_one
    duality_minorant := by
      have h : (ofNatF 9 : R) + ofRatF 107 100 ≤ ofNatF 11 := by
        rw [← ofRatF_one 9, ← ofRatF_one 11, ofRatF_add (by omega) (by omega)]
        exact ofRatF_le_of_cross (by omega) (by omega) (by decide)
      exact le_of_sub_nonneg (by
        have h1 := sub_nonneg_of_le h
        rw [sub_eq_add_neg, neg_add, OrderedField.add_comm (-ofNatF 9), ← OrderedField.add_assoc] at h1
        exact h1)
    piece_a_upper := by
      rw [add_zero, add_zero, add_zero]
      have h10 : (ofNatF 10 : R) + 1 = ofNatF 11 := rfl
      rw [h10]
      exact OrderedField.le_refl _
    piece_b_lower := by
      rw [OrderedField.one_mul, mul_one, sub_eq_add_neg, neg_zero, add_zero]
      have hone : (1 : R) = ofRatF 119 119 := by
        rw [one_eq_ofRatF]; exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
      have hsub : (1 : R) - ofRatF 12 119 = ofRatF 107 119 := by
        have hadd : (ofRatF 107 119 : R) + ofRatF 12 119 = 1 := by
          rw [ofRatF_add (by omega) (by omega), hone]
          exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
        rw [← hadd, sub_eq_add_neg, OrderedField.add_assoc, add_right_neg, add_zero]
      rw [hsub, ofRatF_mul (by omega) (by omega)]
      exact ofRatF_le_of_cross (by omega) (by omega) (by decide)
    delta_excision := by rw [OrderedField.one_mul]; exact OrderedField.le_refl _
    dom_init_exp := by rw [add_zero, mul_one]; exact ofRatF_nonneg 1 149
    dom_err_a := by rw [mul_one]; exact ofRatF_nonneg 1 149
    dom_err_b := by rw [mul_one]; exact ofRatF_nonneg 1 149
  }
  exact ⟨H, theorem_effective_k0_dirichlet_polya H⟩

/-- Generic k-dependent non-vacuity witness for FiveComponentAssembly over any OrderedField. -/
theorem concrete_five_component_field_witness :
    ∃ A : FiveComponentAssembly R,
      ∀ k : R,
        max5 A.K_10K1 A.K_B A.K_init_exp A.K_A_err A.K_B_err ≤ k →
        A.N_D k ≤ A.W_d k - ofRatF 1 20 * A.B_d k ∧ A.N_D k < A.W_d k := by
  have h107_eq : (ofRatF 119 100 : R) * (1 - ofRatF 12 119) = ofRatF 107 100 := by
    have hone : (1 : R) = ofRatF 119 119 := by
      rw [one_eq_ofRatF]; exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
    have hsub : (1 : R) - ofRatF 12 119 = ofRatF 107 119 := by
      have hadd : (ofRatF 107 119 : R) + ofRatF 12 119 = 1 := by
        rw [ofRatF_add (by omega) (by omega), hone]
        exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
      rw [← hadd, sub_eq_add_neg, OrderedField.add_assoc, add_right_neg, add_zero]
    rw [hsub, ofRatF_mul (by omega) (by omega)]
    exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
  have h7_eq : (1 : R) - ofRatF 107 100 = -(ofRatF 7 100) := by
    have hadd : (1 : R) + ofRatF 7 100 = ofRatF 107 100 := by
      rw [one_eq_ofRatF, ofRatF_add (by omega) (by omega)]
    have h0 : (1 : R) - ofRatF 107 100 + ofRatF 7 100 = 0 := by
      rw [sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_comm (-(ofRatF 107 100)),
          ← OrderedField.add_assoc, hadd, add_right_neg]
    rw [OrderedField.add_comm] at h0
    exact (neg_eq_of_add_eq_zero h0).symm
  let A : FiveComponentAssembly R := {
    K_10K1 := 1
    K_B := ofNatF 2
    K_init_exp := ofNatF 3
    K_A_err := ofNatF 4
    K_B_err := ofNatF 5
    c1_geom := 1
    delta := ofRatF 12 119
    delta_excision := by rw [OrderedField.one_mul]; exact OrderedField.le_refl _
    N_D := fun k => k * k - ofRatF 7 100 * k
    W_d := fun k => k * k
    B_d := fun k => k
    s_ext := fun k => k * k + k
    tr_Q2 := fun k => ofRatF 107 100 * k
    E_init := fun _ => 0
    E_A := fun _ => 0
    E_exp := fun _ => 0
    E_B := fun _ => 0
    B_d_pos := fun k hk => by
      have h01 : (0 : R) < 1 := zero_lt_one
      have ⟨h01_le, h01_nle⟩ := (OrderedField.lt_iff_le_not_le 0 1).mp h01
      exact (OrderedField.lt_iff_le_not_le 0 k).mpr
        ⟨OrderedField.le_trans h01_le hk, fun hk0 => h01_nle (OrderedField.le_trans hk hk0)⟩
    duality_minorant := fun k => by
      have heq : k * k + k - ofRatF 107 100 * k = k * k - ofRatF 7 100 * k := by
        rw [sub_eq_add_neg, sub_eq_add_neg, OrderedField.add_assoc]
        have hfac : k + -(ofRatF 107 100 * k) = ((1 : R) - ofRatF 107 100) * k := by
          rw [sub_eq_add_neg, right_distrib, OrderedField.one_mul, neg_mul]
        rw [hfac, h7_eq, neg_mul]
      rw [heq]
      exact OrderedField.le_refl _
    piece_a_holds := fun k _ => by
      rw [add_zero, add_zero, add_zero]
      exact OrderedField.le_refl _
    piece_b_holds := fun k _ => by
      rw [OrderedField.one_mul, h107_eq, sub_eq_add_neg, neg_zero, add_zero]
      exact OrderedField.le_refl _
    init_exp_dom := fun k hk => by
      rw [add_zero]
      exact OrderedField.mul_nonneg (ofRatF_nonneg 1 149)
        (OrderedField.le_trans (ofNatF_nonneg 3) hk)
    a_err_dom := fun k hk =>
      OrderedField.mul_nonneg (ofRatF_nonneg 1 149)
        (OrderedField.le_trans (ofNatF_nonneg 4) hk)
    b_err_dom := fun k hk =>
      OrderedField.mul_nonneg (ofRatF_nonneg 1 149)
        (OrderedField.le_trans (ofNatF_nonneg 5) hk)
  }
  exact ⟨A, fun k hk => theorem_five_component_dirichlet_polya A k hk⟩

end MasterAssembly

/-- Constructive non-vacuity witness on ExactRat proving all hypotheses are mutually consistent. -/
theorem concrete_rat_consistency_witness :
    ∃ H : EffectiveK0PDEHypotheses ExactRat, H.N_D < H.W_d :=
  concrete_field_consistency_witness (R := ExactRat)

/-- Constructive k-dependent non-vacuity witness for FiveComponentAssembly on ExactRat
    proving all five component thresholds and k-dependent analytic hypotheses are mutually satisfiable. -/
theorem concrete_five_component_rat_witness :
    ∃ A : FiveComponentAssembly ExactRat,
      ∀ k : ExactRat,
        max5 A.K_10K1 A.K_B A.K_init_exp A.K_A_err A.K_B_err ≤ k →
        A.N_D k ≤ A.W_d k - ofRatF 1 20 * A.B_d k ∧ A.N_D k < A.W_d k :=
  concrete_five_component_field_witness (R := ExactRat)

end PolyaEffectiveK0
