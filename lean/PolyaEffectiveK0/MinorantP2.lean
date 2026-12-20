/-
  PolyaEffectiveK0/MinorantP2.lean
  Exact rational algebra for the positive trigonometric minorant P_2^+ (mean 119/400,
  4*mean = 119/100, strict positivity on S^1, exact Fourier expansion, and Q_2^+ match).
-/
import PolyaEffectiveK0.OrderedField

namespace PolyaEffectiveK0

section MinorantP2

variable {R : Type} [OrderedField R]

/-- Exact mean of P_2^+: 9/25 - 1/16 = 119/400. -/
theorem p2_mean_identity :
    (ofRatF 9 25 : R) - ofRatF 1 16 = ofRatF 119 400 := by
  have h : (ofRatF 119 400 : R) + ofRatF 1 16 = ofRatF 9 25 := by
    rw [ofRatF_add (by omega) (by omega)]
    exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
  rw [← h, sub_eq_add_neg, OrderedField.add_assoc, add_right_neg, add_zero]

/-- Four times the mean of P_2^+ equals 119/100 (= 1.19). -/
theorem p2_four_mean_eq :
    (ofNatF 4 : R) * ofRatF 119 400 = ofRatF 119 100 := by
  rw [← ofRatF_one 4, ofRatF_mul (by omega) (by omega)]
  exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)

/-- Operator trace coefficient sum: 47/200 + 1/16 = 119/400. -/
theorem p2_operator_coeff_sum :
    (ofRatF 47 200 : R) + ofRatF 1 16 = ofRatF 119 400 := by
  rw [ofRatF_add (by omega) (by omega)]
  exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)

/-- P_2^+(0) = 119/400 - 47/200 - 1/16 = 0. -/
theorem p2_at_zero :
    (ofRatF 119 400 : R) - ofRatF 47 200 - ofRatF 1 16 = 0 := by
  rw [sub_eq_add_neg, sub_eq_add_neg, OrderedField.add_assoc, ← neg_add,
      p2_operator_coeff_sum, add_right_neg]

/-- Exact squared positivity margin: (9/25)^2 = (1/8)^2 + (3/25)^2 + 3983/40000. -/
theorem p2_positivity_margin_sq :
    (ofRatF 1 8 : R) * ofRatF 1 8 + ofRatF 3 25 * ofRatF 3 25 + ofRatF 3983 40000 =
    ofRatF 9 25 * ofRatF 9 25 := by
  rw [ofRatF_mul (by omega) (by omega), ofRatF_mul (by omega) (by omega),
      ofRatF_mul (by omega) (by omega),
      ofRatF_add (by omega) (by omega), ofRatF_add (by omega) (by omega)]
  exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)

/-- Cauchy-Schwarz inequality in 2D: (a*c + b*s)^2 <= (a^2 + b^2)*(c^2 + s^2). -/
theorem cauchy_schwarz_2d (a b c s : R) :
    (a * c + b * s) * (a * c + b * s) ≤ (a * a + b * b) * (c * c + s * s) := by
  apply le_of_sub_nonneg
  have hdiff : (a * a + b * b) * (c * c + s * s) - (a * c + b * s) * (a * c + b * s) =
      (a * s - b * c) * (a * s - b * c) := by
    have hL : (a * a + b * b) * (c * c + s * s) =
        a * a * (c * c) + a * a * (s * s) + (b * b * (c * c) + b * b * (s * s)) := by
      rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
    have hR : (a * c + b * s) * (a * c + b * s) =
        a * a * (c * c) + (a * c * (b * s) + a * c * (b * s)) + b * b * (s * s) := by
      rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
      have e1 : a * c * (a * c) = a * a * (c * c) := by
        rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc c a c, OrderedField.mul_comm c a,
            OrderedField.mul_assoc a c c, ← OrderedField.mul_assoc]
      have e2 : b * s * (b * s) = b * b * (s * s) := by
        rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc s b s, OrderedField.mul_comm s b,
            OrderedField.mul_assoc b s s, ← OrderedField.mul_assoc]
      have e3 : b * s * (a * c) = a * c * (b * s) := OrderedField.mul_comm _ _
      rw [e1, e2, e3, OrderedField.add_assoc, ← OrderedField.add_assoc (a * c * (b * s)),
          OrderedField.add_assoc (a * a * (c * c))]
    have hS : (a * s - b * c) * (a * s - b * c) =
        a * a * (s * s) + b * b * (c * c) - (a * c * (b * s) + a * c * (b * s)) := by
      rw [sub_eq_add_neg, right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
          mul_neg, neg_mul, neg_mul_neg]
      have e1 : a * s * (a * s) = a * a * (s * s) := by
        rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc s a s, OrderedField.mul_comm s a,
            OrderedField.mul_assoc a s s, ← OrderedField.mul_assoc]
      have e2 : b * c * (b * c) = b * b * (c * c) := by
        rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc c b c, OrderedField.mul_comm c b,
            OrderedField.mul_assoc b c c, ← OrderedField.mul_assoc]
      have e3 : a * s * (b * c) = a * c * (b * s) := by
        rw [OrderedField.mul_assoc, ← OrderedField.mul_assoc s b c, OrderedField.mul_comm s b,
            OrderedField.mul_assoc b s c, OrderedField.mul_comm s c, ← OrderedField.mul_assoc b c s,
            OrderedField.mul_comm b c, OrderedField.mul_assoc c b s, ← OrderedField.mul_assoc]
      have e4 : b * c * (a * s) = a * c * (b * s) := by rw [OrderedField.mul_comm, e3]
      rw [e1, e2, e3, e4, sub_eq_add_neg, neg_add]
      calc a * a * (s * s) + -(a * c * (b * s)) + (-(a * c * (b * s)) + b * b * (c * c))
          = a * a * (s * s) + (-(a * c * (b * s)) + (-(a * c * (b * s)) + b * b * (c * c))) :=
            OrderedField.add_assoc _ _ _
        _ = a * a * (s * s) + (-(a * c * (b * s)) + (b * b * (c * c) + -(a * c * (b * s)))) := by
            rw [OrderedField.add_comm (-(a * c * (b * s))) (b * b * (c * c))]
        _ = a * a * (s * s) + (b * b * (c * c) + (-(a * c * (b * s)) + -(a * c * (b * s)))) := by
            rw [add_left_comm (-(a * c * (b * s))) (b * b * (c * c))]
        _ = a * a * (s * s) + b * b * (c * c) + (-(a * c * (b * s)) + -(a * c * (b * s))) := by
            rw [← OrderedField.add_assoc]
    rw [hL, hR, hS, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add]
    have hcancel : ∀ x y z w : R,
        (x + y + (z + w)) + ((-(x) + -(a * c * (b * s) + a * c * (b * s))) + -(w)) =
        (y + z) + -(a * c * (b * s) + a * c * (b * s)) := by
      intro x y z w
      let u := -(a * c * (b * s) + a * c * (b * s))
      have ha : (x + y + (z + w)) = (x + (y + z)) + w := by
        rw [OrderedField.add_assoc x y (z + w), ← OrderedField.add_assoc y z w, ← OrderedField.add_assoc x (y + z) w]
      rw [ha]
      calc ((x + (y + z)) + w) + ((-(x) + u) + -(w))
          = (x + (y + z)) + (w + (-(w) + (-(x) + u))) := by
            rw [OrderedField.add_assoc (x + (y + z)) w, OrderedField.add_comm (-(x) + u) (-(w))]
        _ = (x + (y + z)) + (0 + (-(x) + u)) := by
            rw [← OrderedField.add_assoc w (-(w)), add_right_neg]
        _ = ((x + (y + z)) + -(x)) + u := by
            rw [OrderedField.zero_add, ← OrderedField.add_assoc]
        _ = ((x + -(x)) + (y + z)) + u := by
            rw [OrderedField.add_assoc x (y + z) (-(x)), OrderedField.add_comm (y + z) (-(x)),
                ← OrderedField.add_assoc x (-(x)) (y + z)]
        _ = (y + z) + u := by rw [add_right_neg, OrderedField.zero_add]
    exact hcancel _ _ _ _
  rw [hdiff]
  exact sq_nonneg _

/-- Strictly positive second factor of P_2^+ on the unit circle c^2 + s^2 = 1. -/
theorem p2_second_factor_pos {c s : R} (hunit : c * c + s * s = 1) :
    (0 : R) < ofRatF 9 25 + ofRatF 1 8 * c - ofRatF 3 25 * s := by
  let L := ofRatF 1 8 * c - ofRatF 3 25 * s
  have hcs := cauchy_schwarz_2d (ofRatF 1 8 : R) (-ofRatF 3 25) c s
  have hL : ofRatF 1 8 * c + (-ofRatF 3 25) * s = L := by
    simp only [L, sub_eq_add_neg, neg_mul]
  rw [hL, hunit, mul_one, neg_mul_neg] at hcs
  have hmargin : (0 : R) < ofRatF 3983 40000 := ofRatF_pos 3982 39999
  have hsq_lt : L * L < ofRatF 9 25 * ofRatF 9 25 := by
    have hsub := add_lt_add_left hmargin (ofRatF 1 8 * ofRatF 1 8 + ofRatF 3 25 * ofRatF 3 25)
    rw [add_zero, p2_positivity_margin_sq] at hsub
    exact lt_of_le_of_lt hcs hsub
  -- Rewrite target in terms of 9/25 + L
  have htarget : ofRatF 9 25 + ofRatF 1 8 * c - ofRatF 3 25 * s = ofRatF 9 25 + L := by
    simp only [L, sub_eq_add_neg, OrderedField.add_assoc]
  rw [htarget]
  -- Since (9/25)^2 > L^2 and 9/25 > 0, we must have 9/25 + L > 0
  refine Classical.byContradiction fun hnot => ?_
  have hle : ofRatF 9 25 + L ≤ 0 := by
    cases OrderedField.le_total (ofRatF 9 25 + L) 0 with
    | inl h => exact h
    | inr h =>
      have hpos : (0 : R) < ofRatF 9 25 + L := by
        rw [OrderedField.lt_iff_le_not_le]
        refine ⟨h, ?_⟩
        intro hle0
        have heq : ofRatF 9 25 + L = 0 := OrderedField.le_antisymm hle0 h
        have hLneg : L = -(ofRatF 9 25) := by
          rw [OrderedField.add_comm] at heq
          have := neg_eq_of_add_eq_zero heq
          rw [← this, neg_neg]
        rw [hLneg, neg_mul_neg] at hsq_lt
        exact (OrderedField.lt_iff_le_not_le _ _).mp hsq_lt |>.2 (OrderedField.le_refl _)
      exact False.elim (hnot hpos)
  have hnegL : ofRatF 9 25 ≤ -L := by
    have h1 := add_le_add_right hle (-L)
    rw [OrderedField.zero_add, OrderedField.add_assoc, add_right_neg, add_zero] at h1
    exact h1
  have h9pos : (0 : R) ≤ ofRatF 9 25 := ofRatF_nonneg 9 24
  have hnegL_nonneg : (0 : R) ≤ -L := OrderedField.le_trans h9pos hnegL
  have hsq_ge : ofRatF 9 25 * ofRatF 9 25 ≤ L * L := by
    have h1 := OrderedField.le_trans
      (mul_le_mul_of_nonneg_left hnegL h9pos)
      (mul_le_mul_of_nonneg_right hnegL hnegL_nonneg)
    rw [neg_mul_neg] at h1
    exact h1
  exact (OrderedField.lt_iff_le_not_le _ _).mp hsq_lt |>.2 hsq_ge

/-- Nonnegativity of P_2^+ everywhere on the unit circle c^2 + s^2 = 1. -/
theorem p2_nonneg_on_circle {c s : R} (hunit : c * c + s * s = 1) :
    (0 : R) ≤ (1 - c) * (ofRatF 9 25 + ofRatF 1 8 * c - ofRatF 3 25 * s) := by
  have hc_le_one : c ≤ 1 := by
    have hc2 : c * c ≤ 1 := by
      have hs2 := sq_nonneg s
      have h1 := OrderedField.add_le_add_left 0 (s * s) (c * c) hs2
      rw [add_zero, hunit] at h1
      exact h1
    refine Classical.byContradiction fun hnot => ?_
    have h1ltc : 1 ≤ c := (OrderedField.le_total c 1).resolve_left hnot
    have h1gtc : (0 : R) ≤ c := OrderedField.le_trans zero_le_one h1ltc
    have hsq : 1 ≤ c * c := by
      have h := OrderedField.le_trans
        (mul_le_mul_of_nonneg_left h1ltc zero_le_one)
        (mul_le_mul_of_nonneg_right h1ltc h1gtc)
      rw [OrderedField.one_mul] at h
      exact h
    have hceq : c * c = 1 := OrderedField.le_antisymm hc2 hsq
    -- If c >= 1 and c^2 = 1, then (c - 1)*(c + 1) = 0 with c + 1 > 0 => c = 1, contradicting hnot
    have h1 : (c - 1) * (c + 1) = 0 := by
      rw [sub_eq_add_neg, right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
          mul_one, neg_mul, OrderedField.one_mul, neg_mul, OrderedField.one_mul]
      rw [OrderedField.add_assoc (c * c), OrderedField.add_comm c (-c + -1),
          OrderedField.add_assoc (-c) (-1) c, OrderedField.add_comm (-1) c,
          ← OrderedField.add_assoc (-c) c (-1), OrderedField.add_left_neg, OrderedField.zero_add,
          hceq, add_right_neg]
    have hcp1_pos : (0 : R) < c + 1 := by
      rw [OrderedField.add_comm]
      exact add_pos_of_pos_of_nonneg zero_lt_one h1gtc
    have hc_sub : c - 1 = 0 := by
      have h2 := congrArg (· * OrderedField.inv (c + 1)) h1
      rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel _ (ne_zero_of_pos hcp1_pos),
          mul_one, zero_mul] at h2
      exact h2
    have hce : c = 1 := by
      have h3 := congrArg (· + 1) hc_sub
      rw [sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero, OrderedField.zero_add] at h3
      exact h3
    exact hnot (hce ▸ OrderedField.le_refl (1 : R))
  have h1mc : (0 : R) ≤ 1 - c := sub_nonneg_of_le hc_le_one
  have hsf : (0 : R) ≤ ofRatF 9 25 + ofRatF 1 8 * c - ofRatF 3 25 * s :=
    (OrderedField.lt_iff_le_not_le _ _).mp (p2_second_factor_pos hunit) |>.1
  exact OrderedField.mul_nonneg h1mc hsf

/-- Exact Fourier expansion of P_2^+ from double-angle identities c^2 = (1 + c2)/2 and c*s = s2/2:
    (1 - c)*(9/25 + (1/8)*c - (3/25)*s) = 119/400 - (47/200)*c - (1/16)*c2 - (3/25)*s + (3/50)*s2. -/
theorem p2_fourier_expansion {c s c2 s2 : R}
    (hc2 : c * c = ofRatF 1 2 * (1 + c2))
    (hs2 : c * s = ofRatF 1 2 * s2) :
    (1 - c) * (ofRatF 9 25 + ofRatF 1 8 * c - ofRatF 3 25 * s) =
    ofRatF 119 400 - ofRatF 47 200 * c - ofRatF 1 16 * c2 - ofRatF 3 25 * s + ofRatF 3 50 * s2 := by
  have h18_12 : (ofRatF 1 8 : R) * ofRatF 1 2 = ofRatF 1 16 := by
    rw [ofRatF_mul (by omega) (by omega)]
  have h325_12 : (ofRatF 3 25 : R) * ofRatF 1 2 = ofRatF 3 50 := by
    rw [ofRatF_mul (by omega) (by omega)]
  have hc_coeff : (ofRatF 1 8 : R) - ofRatF 9 25 = -(ofRatF 47 200) := by
    have hadd : (ofRatF 1 8 : R) + ofRatF 47 200 = ofRatF 9 25 := by
      rw [ofRatF_add (by omega) (by omega)]
      exact ofRatF_eq_of_cross (by omega) (by omega) (by decide)
    have h1 : (ofRatF 1 8 : R) - ofRatF 9 25 + ofRatF 47 200 = 0 := by
      rw [sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_comm (-(ofRatF 9 25)),
          ← OrderedField.add_assoc, hadd, add_right_neg]
    rw [OrderedField.add_comm] at h1
    exact (neg_eq_of_add_eq_zero h1).symm
  -- Expand LHS: (1 - c)*(A + B*c - D*s) = A + B*c - D*s - A*c - B*c^2 + D*c*s
  rw [sub_eq_add_neg (1 : R) c, right_distrib, OrderedField.one_mul, neg_mul]
  rw [sub_eq_add_neg (ofRatF 9 25 + ofRatF 1 8 * c), OrderedField.left_distrib,
      OrderedField.left_distrib, mul_neg, neg_add, neg_add, neg_neg]
  have hm1 : c * (ofRatF 1 8 * c) = ofRatF 1 16 + ofRatF 1 16 * c2 := by
    rw [mul_left_comm, hc2, ← OrderedField.mul_assoc, h18_12, OrderedField.left_distrib, mul_one]
  have hm2 : c * (ofRatF 3 25 * s) = ofRatF 3 50 * s2 := by
    rw [mul_left_comm, hs2, ← OrderedField.mul_assoc, h325_12]
  have hm3 : c * ofRatF 9 25 = ofRatF 9 25 * c := OrderedField.mul_comm _ _
  rw [hm1, hm2, hm3, neg_add (ofRatF 1 16)]
  -- Group like terms: (9/25 - 1/16) + (1/8 - 9/25)*c - (1/16)*c2 - (3/25)*s + (3/50)*s2
  let a := (ofRatF 9 25 : R); let b := ofRatF 1 8 * c; let d := -(ofRatF 3 25 * s)
  let ma : R := -(ofRatF 9 25 * c); let m16 : R := -(ofRatF 1 16); let mc2 : R := -(ofRatF 1 16 * c2)
  let e := ofRatF 3 50 * s2
  have hrearr : (a + b + d) + ((ma + (m16 + mc2)) + e) =
      ((a + m16) + (b + ma) + mc2 + d) + e := by
    calc (a + b + d) + ((ma + (m16 + mc2)) + e)
        = ((a + b + d) + (ma + (m16 + mc2))) + e := by rw [← OrderedField.add_assoc]
      _ = ((a + m16) + (b + ma) + mc2 + d) + e := by
          congr 1
          calc (a + b + d) + (ma + (m16 + mc2))
              = (a + b) + (d + (ma + (m16 + mc2))) := OrderedField.add_assoc _ _ _
            _ = (a + b) + ((ma + (m16 + mc2)) + d) := by rw [OrderedField.add_comm d]
            _ = ((a + b) + (ma + (m16 + mc2))) + d := by rw [← OrderedField.add_assoc]
            _ = ((a + m16) + (b + ma) + mc2) + d := by
                congr 1
                calc (a + b) + (ma + (m16 + mc2))
                    = (a + b) + ((ma + m16) + mc2) := by rw [← OrderedField.add_assoc ma m16 mc2]
                  _ = ((a + b) + (ma + m16)) + mc2 := by rw [← OrderedField.add_assoc]
                  _ = ((a + m16) + (b + ma)) + mc2 := by
                      congr 1
                      calc (a + b) + (ma + m16)
                          = a + (b + (ma + m16)) := OrderedField.add_assoc a b _
                        _ = a + ((b + ma) + m16) := by rw [← OrderedField.add_assoc b ma m16]
                        _ = a + (m16 + (b + ma)) := by rw [OrderedField.add_comm (b + ma) m16]
                        _ = (a + m16) + (b + ma) := by rw [← OrderedField.add_assoc]
  change (a + b + d) + ((ma + (m16 + mc2)) + e) = _
  rw [hrearr]
  have ht1 : a + m16 = ofRatF 119 400 := p2_mean_identity
  have ht2 : b + ma = -(ofRatF 47 200 * c) := by
    show ofRatF 1 8 * c + -(ofRatF 9 25 * c) = -(ofRatF 47 200 * c)
    rw [← neg_mul, ← right_distrib, ← sub_eq_add_neg, hc_coeff, neg_mul]
  rw [ht1, ht2]
  rfl

end MinorantP2

end PolyaEffectiveK0
