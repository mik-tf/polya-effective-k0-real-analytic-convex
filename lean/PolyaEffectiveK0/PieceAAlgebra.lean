/-
  PolyaEffectiveK0/PieceAAlgebra.lean
  Standalone zero-Mathlib Lean 4 proofs of all Piece A algebraic lemmas:
    - Lemma B coercivity constant algebra (commutator < 19, Subcase 1a < 1/3 < 1/2,
      Subcase 1b < 1/8, C_* < 200, Region 2 < 2.19 < 200, and complex-scaling denominator bound)
    - Link E Cauchy/binomial re-expansion (C(j+s, s) <= C(L, s), sum C(L,s)*4^s = 5^L,
      25/(50e) < 1/5, and Re(w^2) >= 9/16 on |w - 1| <= 1/4)
    - Link F (N1 Cauchy repeated-integration factorial (m-1)*(m-2)! = (m-1)! for all m >= 2,
      and Two-Constants net decay prefactor positivity).
-/
import PolyaEffectiveK0.OrderedField

namespace PolyaEffectiveK0

/-! ### Part 1: Exact Combinatorial Identities (Nat, zero axioms) -/

/-- Exact Nat binomial coefficient C(n, k). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_mono_left : ∀ {m n k : Nat}, m ≤ n → choose m k ≤ choose n k := by
  intro m n k h
  induction h with
  | refl => exact Nat.le_refl _
  | @step n' hmn ih =>
    cases k with
    | zero => simp [choose]
    | succ k' =>
      simp only [choose]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- Exact binomial inequality used in Link E (Opus Pass 3 N2): C(j + s, s) <= C(L, s) for j + s <= L. -/
theorem link_e_choose_le {j s L : Nat} (h : j + s ≤ L) :
    choose (j + s) s ≤ choose L s :=
  choose_mono_left h

/-- Sum over k = 0..n of f k. -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => sumRange f n + f (n + 1)

theorem sumRange_add (f g : Nat → Nat) : ∀ n : Nat,
    sumRange (fun k => f k + g k) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
    simp only [sumRange, sumRange_add f g n]
    omega

theorem sumRange_mul_right (f : Nat → Nat) (c : Nat) : ∀ n : Nat,
    sumRange (fun k => f k * c) n = sumRange f n * c
  | 0 => rfl
  | n + 1 => by
    simp only [sumRange, sumRange_mul_right f c n, Nat.add_mul]

theorem choose_gt_zero {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [choose]
      have h1 : n' < k' := by omega
      have h2 : n' < k' + 1 := by omega
      rw [ih h1, ih h2]

theorem sumRange_shift_choose (n : Nat) :
    sumRange (fun s => choose (n + 1) s * 4 ^ s) (n + 1) =
    sumRange (fun s => choose n s * 4 ^ s) n +
    4 * sumRange (fun s => choose n s * 4 ^ s) n := by
  -- Expand sum_{s=0}^{n+1} C(n+1, s) * 4^s by Pascal's identity
  have hsplit : ∀ m : Nat,
      sumRange (fun s => choose (n + 1) s * 4 ^ s) (m + 1) =
      sumRange (fun s => choose n s * 4 ^ s) (m + 1) +
      4 * sumRange (fun s => choose n s * 4 ^ s) m := by
    intro m
    induction m with
    | zero =>
      simp only [sumRange, choose, Nat.pow_zero]
      omega
    | succ m' ih =>
      have hs1 : sumRange (fun s => choose (n + 1) s * 4 ^ s) (m' + 1 + 1) =
          sumRange (fun s => choose (n + 1) s * 4 ^ s) (m' + 1) + choose (n + 1) (m' + 1 + 1) * 4 ^ (m' + 1 + 1) := rfl
      have hs2 : sumRange (fun s => choose n s * 4 ^ s) (m' + 1 + 1) =
          sumRange (fun s => choose n s * 4 ^ s) (m' + 1) + choose n (m' + 1 + 1) * 4 ^ (m' + 1 + 1) := rfl
      have hs3 : sumRange (fun s => choose n s * 4 ^ s) (m' + 1) =
          sumRange (fun s => choose n s * 4 ^ s) m' + choose n (m' + 1) * 4 ^ (m' + 1) := rfl
      rw [hs1, ih, hs2]
      have hch : choose (n + 1) (m' + 1 + 1) = choose n (m' + 1) + choose n (m' + 1 + 1) := rfl
      rw [hch, Nat.add_mul, Nat.pow_succ 4 (m' + 1)]
      have hpow : choose n (m' + 1) * (4 ^ (m' + 1) * 4) = 4 * (choose n (m' + 1) * 4 ^ (m' + 1)) := by
        rw [Nat.mul_comm (4 ^ (m' + 1)) 4, ← Nat.mul_assoc, Nat.mul_comm (choose n (m' + 1)) 4, Nat.mul_assoc]
      rw [hpow, hs3, Nat.mul_add]
      omega
  rw [hsplit n]
  simp only [sumRange]
  rw [choose_gt_zero (Nat.lt_succ_self n), Nat.zero_mul, Nat.add_zero]

/-- Exact binomial sum identity used in Link E (N2): sum_{s=0}^L C(L, s) * 4^s = 5^L. -/
theorem link_e_binom_sum_four_pow : ∀ L : Nat,
    sumRange (fun s => choose L s * 4 ^ s) L = 5 ^ L
  | 0 => rfl
  | L + 1 => by
    rw [sumRange_shift_choose L, link_e_binom_sum_four_pow L]
    rw [Nat.pow_succ]
    omega

/-- Exact Nat factorial for Link F N1. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Link F N1 exact Cauchy repeated-integration factorial identity: (m - 1) * (m - 2)! = (m - 1)! for all m >= 2. -/
theorem link_f_n1_cauchy_factorial (m : Nat) (hm : 2 ≤ m) :
    (m - 1) * fact (m - 2) = fact (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp [fact]

/-! ### Part 2: Exact Rational Constants (Lemma B, Link E, Link F) -/

/-- Exact rational Lemma B commutator bound: with pi_lo = 31415926 / 10^7, 16/pi_lo + 128/pi_lo^2 < 19. -/
theorem lemma_b_commutator_lt_19 :
    16 * 10000000 * 31415926 + 128 * 10000000 * 10000000 < 19 * 31415926 * 31415926 := by
  decide

/-- Exact rational Lemma B Subcase 1a: ||v||^2 coefficient < 1/3 (< 1/2) and C_* <= 200. -/
theorem lemma_b_subcase_1a_coeff_lt_third :
    -- With c0 = 3/1000, sin2t_lo = 7071/10000, poincare_hi = 2594/100, alpha_1a_lo = 76/100:
    -- (3/1000)/(7071/10000) * (2594/100 + 38/(76/100)) = (30/7071) * (7594/100) < 1/3
    30 * 7594 * 3 < 7071 * 100 := by
  decide

theorem lemma_b_subcase_1a_Cstar_lt_200 :
    -- (3/2) * (2/(76/100) + (7594/100)/(7071/10000)) * (1001/1000) < 200
    -- Simplify: 2/(76/100) = 200/76 < 264/100, (7594/100)/(7071/10000) = 759400/7071 < 10740/100
    -- Total bracket < 11004/100; (3/2) * (11004/100) * (1001/1000) < 200
    (200 * 100 < 264 * 76) ∧
    (759400 * 100 < 10740 * 7071) ∧
    (3 * (264 + 10740) * 1001 < 2 * 100 * 1000 * 200) := by
  decide

/-- Exact rational Lemma B Subcase 1b: ||v||^2 coefficient < 1/8 and C_* <= 200. -/
theorem lemma_b_subcase_1b_closure :
    -- beta_0 <= c0/4 = 3/4000, alpha_1b_lo = 539/1000, poincare_hi = 2594/100, 38/0.539 < 7051/100
    -- bracket_1b = 2/0.539 + (25.94 + 70.51)/0.7071 < 3.72 + 136.41 = 140.13
    -- v_coeff_1b = (3/4000)/0.7071 * 96.45 < 1/8
    -- (8/7) * 140.13 * 1.112 < 200
    (38 * 1000 * 100 < 7051 * 539) ∧
    (3 * 10000 * (2594 + 7051) * 8 < 4000 * 7071 * 100) ∧
    (2 * 1000 * 100 < 372 * 539) ∧
    ((2594 + 7051) * 10000 < 13641 * 7071) ∧
    (8 * (372 + 13641) * 1112 < 7 * 100 * 1000 * 200) := by
  decide

/-- Exact rational Lemma B Region 2 (N7): sin(2*alpha) >= 1/sqrt(2) > 7071/10000, margin > 457/1000, res < 219/100 < 200. -/
theorem lemma_b_region2_n7 :
    (7071 * 7071 * 2 < 10000 * 10000) ∧
    (7071 - 2500 > 4570) ∧
    (1000 * 100 < 219 * 457) := by
  decide

/-- Link E N2 exact rational ratio: with e_lo = 271828 / 100000, 25 / (50 * e_lo) < 1/5. -/
theorem link_e_n2_ratio_lt_one_fifth :
    25 * 100000 * 5 < 50 * 271828 := by
  decide

/-- Link E N4: elliptic domain 1/(4*sqrt(2)) > 1/6 (since 4^2 * 2 = 32 < 36 = 6^2). -/
theorem link_e_n4_top_sector_in_elliptic :
    4 * 4 * 2 < 6 * 6 := by
  decide

/-- Link F Two-Constants prefactor positivity: c_hm = 476/10000, c_star = 3/4000 => c_hm * c_star / 2 = 357/20000000 > 0. -/
theorem link_f_two_constants_prefactor :
    476 * 3 * 1 = 357 * 4 ∧ 10000 * 4000 * 2 = 20000000 * 4 := by
  decide

/-- Link D explicit resolvent multiplier constants: 2^(4/3) < 252/100, 1 + 5*504 = 2521, 16*2521 = 40336. -/
theorem link_d_resolvent_factor_bound :
    (16 * 1000000 < 252 * 252 * 252) ∧
    (1 + 5 * 504 = 2521) ∧
    (16 * 2521 = 40336) := by
  decide

/-- Link D free-resolvent & Combes-Thomas telescoping rational bounds (M1 and M2):
    sin(pi/8) - 10^-4 > 3/8, (1/128 + 1/1024 = 9/1024 < 1/32), and 36/6400 + 2/2^25 < 1/100. -/
theorem link_d_free_resolvent_and_cutoff_bounds :
    ((3826834 - 1000) * 8 > 3 * 10000000) ∧
    ((8 + 1) * 32 < 1024) ∧
    (36 * 33554432 * 100 + 2 * 6400 * 100 < 6400 * 33554432) := by
  decide

/-- Link E full-wedge Cauchy ratio: 30 / (50 * e_lo) < 1/4 (with e_lo = 271828/100000). -/
theorem link_e_full_wedge_ratio_lt_quarter :
    30 * 100000 * 4 < 50 * 271828 := by
  decide

/-- Link E truncation exponential margin: (21/20)/50 < 1/40 and 40 * e_lo > e_hi^4. -/
theorem link_e_truncation_exp_margin :
    (21 * 40 < 20 * 50) ∧
    (40 * 271828 * 100000 * 100000 * 100000 > 271829 * 271829 * 271829 * 271829) := by
  decide

/-- Link E geometric series bound for all L >= 1: 50 * (125/32) < 200. -/
theorem link_e_geom_series_L_ge_1 :
    50 * 125 < 200 * 32 := by
  decide

section OrderedFieldPieceA

variable {R : Type} [OrderedField R]

/-- Link D form coercivity algebra: for x >= 0 and c2t <= ct, c2t <= 1,
    c2t * (1 + x)^2 <= 1 + 2*ct*x + c2t*x^2. -/
theorem link_d_form_coercivity_real {x ct c2t : R}
    (hx : (0 : R) ≤ x) (h1 : c2t ≤ 1) (h2 : c2t ≤ ct) :
    c2t * ((1 + x) * (1 + x)) ≤ 1 + (ofNatF 2 * ct) * x + c2t * (x * x) := by
  have hexp : c2t * ((1 + x) * (1 + x)) = c2t + (ofNatF 2 * c2t) * x + c2t * (x * x) := by
    have hsq : (1 + x) * (1 + x) = 1 + ofNatF 2 * x + x * x := by
      have h2eq : (ofNatF 2 : R) = 1 + 1 := rfl
      rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
          OrderedField.one_mul, mul_one, h2eq, right_distrib, OrderedField.one_mul,
          ← OrderedField.add_assoc, OrderedField.add_assoc 1 x x]
    rw [hsq, OrderedField.left_distrib, OrderedField.left_distrib, mul_one]
    have hm : c2t * (ofNatF 2 * x) = (ofNatF 2 * c2t) * x := by
      rw [← OrderedField.mul_assoc, OrderedField.mul_comm c2t (ofNatF 2)]
    rw [hm]
  rw [hexp]
  have hmid : (ofNatF 2 * c2t) * x ≤ (ofNatF 2 * ct) * x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (ofNatF_nonneg 2)) hx
  exact add_le_add (add_le_add h1 hmid) (OrderedField.le_refl _)

/-- Link E N4 algebraic proof: on the Cauchy disk |w - k| <= k/4 (u^2 + v^2 <= k^2/16, -k/4 <= u),
    Re(w^2) = (k + u)^2 - v^2 >= (9/16) * k^2. -/
theorem link_e_cauchy_disk_re_w2 {k u v : R}
    (hk : (0 : R) ≤ k)
    (hdisk : u * u + v * v ≤ ofRatF 1 16 * (k * k))
    (hu : -(ofRatF 1 4 * k) ≤ u) :
    ofRatF 9 16 * (k * k) ≤ (k + u) * (k + u) - v * v := by
  -- First show (k + u)^2 - v^2 >= 2*(u + k/2)^2 + (7/16)*k^2 - wait: use direct identity:
  -- (k + u)^2 - v^2 - (9/16) k^2 = (u^2 + v^2 <= k^2/16 => -v^2 >= u^2 - k^2/16)
  -- So (k+u)^2 - v^2 >= k^2 + 2ku + 2u^2 - k^2/16 = (9/16) k^2 + (2u + k/2)*(u + 3k/4)
  -- Even simpler: k^2 + 2ku + 2u^2 - k^2/16 - 9k^2/16 = 2u^2 + 2ku + (6/16) k^2 = 2*(u + k/4)*(u + 3k/4)!
  have hv_le : v * v ≤ ofRatF 1 16 * (k * k) - u * u := by
    have h1 := add_le_add_right hdisk (-(u * u))
    rw [OrderedField.add_comm (u * u) (v * v), OrderedField.add_assoc, add_right_neg, add_zero] at h1
    exact h1
  have hstep1 : (k + u) * (k + u) - (ofRatF 1 16 * (k * k) - u * u) ≤ (k + u) * (k + u) - v * v :=
    sub_le_sub (OrderedField.le_refl _) hv_le
  -- Prove factor nonnegativity: u + k/4 >= 0 and u + 3k/4 >= 0
  have hf1 : (0 : R) ≤ u + ofRatF 1 4 * k := by
    have h1 := add_le_add_right hu (ofRatF 1 4 * k)
    rw [OrderedField.add_left_neg] at h1
    exact h1
  have hf2 : (0 : R) ≤ u + ofRatF 3 4 * k := by
    have hk2 : (0 : R) ≤ ofRatF 1 2 * k := OrderedField.mul_nonneg (ofRatF_nonneg 1 1) hk
    have hsum : ofRatF 1 4 * k + ofRatF 1 2 * k = ofRatF 3 4 * k := by
      rw [← right_distrib, ofRatF_add (by omega) (by omega)]
      congr 1; exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
    have h2 := add_le_add hf1 hk2
    rw [add_zero, OrderedField.add_assoc, hsum] at h2
    exact h2
  have hprod_nonneg : (0 : R) ≤ ofNatF 2 * ((u + ofRatF 1 4 * k) * (u + ofRatF 3 4 * k)) :=
    OrderedField.mul_nonneg (ofNatF_nonneg 2) (OrderedField.mul_nonneg hf1 hf2)
  -- Key algebraic identity:
  -- (k + u)^2 - ((1/16) k^2 - u^2) = (9/16) k^2 + 2 * (u + (1/4) k) * (u + (3/4) k)
  have hcoeff1 : (ofRatF 9 16 : R) + ofRatF 1 16 + ofRatF 6 16 = 1 := by
    rw [ofRatF_add (by omega) (by omega), ofRatF_add (by omega) (by omega), one_eq_ofRatF]
    exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
  have h2_3_16 : (ofNatF 2 : R) * (ofRatF 1 4 * ofRatF 3 4) = ofRatF 6 16 := by
    rw [ofRatF_mul (by omega) (by omega), ← ofRatF_one 2, ofRatF_mul (by omega) (by omega)]
  have h14_34 : (ofRatF 1 4 : R) + ofRatF 3 4 = 1 := by
    rw [ofRatF_add (by omega) (by omega), one_eq_ofRatF]
    exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
  have h2_eq : (ofNatF 2 : R) = 1 + 1 := rfl
  have hid : (k + u) * (k + u) - (ofRatF 1 16 * (k * k) - u * u) =
      ofRatF 9 16 * (k * k) + ofNatF 2 * ((u + ofRatF 1 4 * k) * (u + ofRatF 3 4 * k)) := by
    have hR : ofNatF 2 * ((u + ofRatF 1 4 * k) * (u + ofRatF 3 4 * k)) =
        (u * u + u * u) + (k * u + k * u) + ofRatF 6 16 * (k * k) := by
      have hexp : (u + ofRatF 1 4 * k) * (u + ofRatF 3 4 * k) =
          u * u + k * u + (ofRatF 1 4 * ofRatF 3 4) * (k * k) := by
        rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
        have hm1 : u * (ofRatF 3 4 * k) = ofRatF 3 4 * (k * u) := by
          rw [mul_left_comm, OrderedField.mul_comm u k]
        have hm2 : ofRatF 1 4 * k * u = ofRatF 1 4 * (k * u) := OrderedField.mul_assoc _ _ _
        have hm3 : ofRatF 1 4 * k * (ofRatF 3 4 * k) = (ofRatF 1 4 * ofRatF 3 4) * (k * k) := by
          rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc k (ofRatF 3 4) k,
              OrderedField.mul_comm k (ofRatF 3 4), OrderedField.mul_assoc (ofRatF 3 4) k k,
              ← OrderedField.mul_assoc]
        rw [hm1, hm2, hm3, OrderedField.add_assoc (u * u), ← OrderedField.add_assoc (ofRatF 3 4 * (k * u)),
            ← right_distrib, OrderedField.add_comm (ofRatF 3 4) (ofRatF 1 4), h14_34, OrderedField.one_mul,
            ← OrderedField.add_assoc]
      rw [hexp, OrderedField.left_distrib, OrderedField.left_distrib]
      have hterm3 : ofNatF 2 * ((ofRatF 1 4 * ofRatF 3 4) * (k * k)) = ofRatF 6 16 * (k * k) := by
        rw [← OrderedField.mul_assoc, h2_3_16]
      rw [hterm3, h2_eq, right_distrib, right_distrib, OrderedField.one_mul, OrderedField.one_mul]
    rw [hR]
    -- Expand LHS: (k + u)^2 - (1/16 k^2 - u^2) = k^2 + 2ku + 2u^2 - 1/16 k^2
    have hL : (k + u) * (k + u) - (ofRatF 1 16 * (k * k) - u * u) =
        (k * k - ofRatF 1 16 * (k * k)) + (k * u + k * u) + (u * u + u * u) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, right_distrib,
          OrderedField.left_distrib, OrderedField.left_distrib, OrderedField.mul_comm u k]
      let kk := k * k; let ku := k * u; let uu := u * u; let m16 := -(ofRatF 1 16 * (k * k))
      show (kk + ku + (ku + uu)) + (m16 + uu) = (kk + m16) + (ku + ku) + (uu + uu)
      rw [OrderedField.add_assoc kk ku (ku + uu), ← OrderedField.add_assoc ku ku uu,
          ← OrderedField.add_assoc kk (ku + ku) uu, OrderedField.add_assoc (kk + (ku + ku)) uu (m16 + uu),
          add_left_comm uu m16 uu, ← OrderedField.add_assoc (kk + (ku + ku)) m16 (uu + uu),
          OrderedField.add_assoc kk (ku + ku) m16, OrderedField.add_comm (ku + ku) m16,
          ← OrderedField.add_assoc kk m16 (ku + ku)]
    rw [hL]
    have hk_eq : k * k - ofRatF 1 16 * (k * k) = ofRatF 9 16 * (k * k) + ofRatF 6 16 * (k * k) := by
      have hsub : (ofRatF 9 16 : R) + ofRatF 6 16 = 1 - ofRatF 1 16 := by
        rw [← hcoeff1, OrderedField.add_assoc (ofRatF 9 16) (ofRatF 1 16) (ofRatF 6 16),
            OrderedField.add_comm (ofRatF 1 16) (ofRatF 6 16),
            ← OrderedField.add_assoc (ofRatF 9 16) (ofRatF 6 16) (ofRatF 1 16),
            sub_eq_add_neg, OrderedField.add_assoc, add_right_neg, add_zero]
      calc k * k - ofRatF 1 16 * (k * k)
          = (1 - ofRatF 1 16) * (k * k) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, OrderedField.one_mul, neg_mul]
        _ = (ofRatF 9 16 + ofRatF 6 16) * (k * k) := by rw [← hsub]
        _ = ofRatF 9 16 * (k * k) + ofRatF 6 16 * (k * k) := right_distrib _ _ _
    rw [hk_eq]
    let a := ofRatF 9 16 * (k * k); let b := ofRatF 6 16 * (k * k)
    let c := k * u + k * u; let d := u * u + u * u
    calc a + b + c + d
        = a + (b + (c + d)) := by rw [OrderedField.add_assoc a b c, OrderedField.add_assoc a (b + c) d, OrderedField.add_assoc b c d]
      _ = a + ((d + c) + b) := by rw [OrderedField.add_comm b (c + d), OrderedField.add_comm c d]
  have hstep2 : ofRatF 9 16 * (k * k) ≤ ofRatF 9 16 * (k * k) + ofNatF 2 * ((u + ofRatF 1 4 * k) * (u + ofRatF 3 4 * k)) := by
    have h := OrderedField.add_le_add_left 0 _ (ofRatF 9 16 * (k * k)) hprod_nonneg
    rw [add_zero] at h; exact h
  rw [← hid] at hstep2
  exact OrderedField.le_trans hstep2 hstep1

/-- Link F Two-Constants net decay constant is strictly positive when kappa_min^(2/3) > 0 and c_an > 0. -/
theorem link_f_c_net_pos {kmin23 c_an : R} (hk : (0 : R) < kmin23) (hc : (0 : R) < c_an) :
    (0 : R) < ofRatF 357 20000000 * kmin23 * c_an :=
  mul_pos (mul_pos (ofRatF_pos 356 19999999) hk) hc

end OrderedFieldPieceA

end PolyaEffectiveK0
