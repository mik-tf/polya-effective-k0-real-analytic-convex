/-
  AxiomsCheck.lean
  Prints the exact axiom footprint of every main theorem in PolyaEffectiveK0.
  Expected: standard Lean 4 axioms only (propext, Quot.sound, Classical.choice) or empty;
  zero sorryAx, zero Lean.ofReduceBool (native_decide), zero custom axioms.
-/
import PolyaEffectiveK0

#print axioms PolyaEffectiveK0.p2_mean_identity
#print axioms PolyaEffectiveK0.p2_four_mean_eq
#print axioms PolyaEffectiveK0.p2_operator_coeff_sum
#print axioms PolyaEffectiveK0.p2_at_zero
#print axioms PolyaEffectiveK0.p2_positivity_margin_sq
#print axioms PolyaEffectiveK0.cauchy_schwarz_2d
#print axioms PolyaEffectiveK0.p2_second_factor_pos
#print axioms PolyaEffectiveK0.p2_nonneg_on_circle
#print axioms PolyaEffectiveK0.p2_fourier_expansion
#print axioms PolyaEffectiveK0.link_e_choose_le
#print axioms PolyaEffectiveK0.link_e_binom_sum_four_pow
#print axioms PolyaEffectiveK0.link_f_n1_cauchy_factorial
#print axioms PolyaEffectiveK0.lemma_b_commutator_lt_19
#print axioms PolyaEffectiveK0.lemma_b_subcase_1a_coeff_lt_third
#print axioms PolyaEffectiveK0.lemma_b_subcase_1a_Cstar_lt_200
#print axioms PolyaEffectiveK0.lemma_b_subcase_1b_closure
#print axioms PolyaEffectiveK0.lemma_b_region2_n7
#print axioms PolyaEffectiveK0.link_e_n2_ratio_lt_one_fifth
#print axioms PolyaEffectiveK0.link_e_n4_top_sector_in_elliptic
#print axioms PolyaEffectiveK0.link_f_two_constants_prefactor
#print axioms PolyaEffectiveK0.link_d_resolvent_factor_bound
#print axioms PolyaEffectiveK0.link_d_free_resolvent_and_cutoff_bounds
#print axioms PolyaEffectiveK0.link_e_full_wedge_ratio_lt_quarter
#print axioms PolyaEffectiveK0.link_e_truncation_exp_margin
#print axioms PolyaEffectiveK0.link_e_geom_series_L_ge_1
#print axioms PolyaEffectiveK0.link_d_form_coercivity_real
#print axioms PolyaEffectiveK0.link_e_cauchy_disk_re_w2
#print axioms PolyaEffectiveK0.link_f_c_net_pos
#print axioms PolyaEffectiveK0.piece_b_n11_slab_separation
#print axioms PolyaEffectiveK0.piece_b_n17_cutoff_inside_omega
#print axioms PolyaEffectiveK0.piece_b_n10_case2_margin
#print axioms PolyaEffectiveK0.piece_b_delta_star_d2_d3
#print axioms PolyaEffectiveK0.piece_b_morawetz_closure_constants
#print axioms PolyaEffectiveK0.piece_b_q2_offdiag_sum_lt_half
#print axioms PolyaEffectiveK0.piece_b_c1_geom_bound
#print axioms PolyaEffectiveK0.piece_b_excision_margin
#print axioms PolyaEffectiveK0.error_budget_three_parts
#print axioms PolyaEffectiveK0.net_boundary_coeff_identity
#print axioms PolyaEffectiveK0.theorem_effective_k0_dirichlet_polya_two_term
#print axioms PolyaEffectiveK0.theorem_effective_k0_dirichlet_polya
#print axioms PolyaEffectiveK0.max5_ge_all
#print axioms PolyaEffectiveK0.theorem_five_component_dirichlet_polya
#print axioms PolyaEffectiveK0.concrete_rat_consistency_witness
#print axioms PolyaEffectiveK0.concrete_five_component_rat_witness
