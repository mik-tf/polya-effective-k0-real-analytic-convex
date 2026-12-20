/-
  PolyaEffectiveK0/OrderedField.lean
  Standalone zero-Mathlib ordered field abstraction and constructive exact rational
  model (ExactRat) for the effective K_0(Omega) Dirichlet Polya proof assembly.
-/

namespace PolyaEffectiveK0

class OrderedField (R : Type) extends Zero R, One R, Add R, Neg R, Mul R, LE R, LT R where
  inv : R → R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_left_neg : ∀ a : R, (-a) + a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * inv a = 1
  zero_ne_one : (0 : R) ≠ 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : R, a < b ↔ a ≤ b ∧ ¬ (b ≤ a)
  add_le_add_left : ∀ a b c : R, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, (0 : R) ≤ a → (0 : R) ≤ b → (0 : R) ≤ a * b

section OrderedFieldLemmas

variable {R : Type} [OrderedField R]

instance : Sub R := ⟨fun a b => a + (-b)⟩
instance : Div R := ⟨fun a b => a * OrderedField.inv b⟩

def ofNatF : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 1 => ofNatF n + 1

def ofRatF (num den : Nat) : R := ofNatF num / ofNatF den

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem div_eq_mul_inv (a b : R) : a / b = a * OrderedField.inv b := rfl

theorem add_zero (a : R) : a + 0 = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem add_right_neg (a : R) : a + (-a) = 0 := by
  rw [OrderedField.add_comm, OrderedField.add_left_neg]

theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← OrderedField.add_assoc, OrderedField.add_comm a b, OrderedField.add_assoc]

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← OrderedField.mul_assoc, OrderedField.mul_comm a b, OrderedField.mul_assoc]

theorem mul_one (a : R) : a * 1 = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg ((-a) + ·) h
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, OrderedField.add_left_neg,
      OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← OrderedField.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [OrderedField.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  have h1 : (-a) + (a + b) = (-a) + 0 := congrArg ((-a) + ·) h
  rw [← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add, add_zero] at h1
  exact h1.symm

theorem neg_zero : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (add_zero 0)

theorem neg_neg (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (OrderedField.add_left_neg a)

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + ((-a) + (-b))
      = a + (b + ((-a) + (-b))) := OrderedField.add_assoc a b _
    _ = a + ((-a) + (b + (-b))) := by rw [add_left_comm b (-a) (-b)]
    _ = a + ((-a) + 0) := by rw [add_right_neg]
    _ = a + (-a) := by rw [add_zero]
    _ = 0 := add_right_neg a

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← OrderedField.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [OrderedField.mul_comm, mul_neg, OrderedField.mul_comm]

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedField.le_trans (add_le_add_right h1 c) (OrderedField.add_le_add_left c d b h2)

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := OrderedField.add_le_add_left a b ((-a) + (-b)) h
  have hl : ((-a) + (-b)) + a = -b := by
    rw [OrderedField.add_comm (-a) (-b), OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]
  have hr : ((-a) + (-b)) + b = -a := by
    rw [OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]
  rw [hl, hr] at h1
  exact h1

theorem sub_nonneg_of_le {a b : R} (h : a ≤ b) : (0 : R) ≤ b - a := by
  have h1 := add_le_add_right h (-a)
  rw [add_right_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : (0 : R) ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right h a
  rw [OrderedField.zero_add, sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero] at h1
  exact h1

theorem sub_le_sub {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  add_le_add h1 (neg_le_neg h2)

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg
  have hsub : c * b - c * a = c * (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
  rw [hsub]
  exact OrderedField.mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  cases OrderedField.le_total 0 a with
  | inl h => exact OrderedField.mul_nonneg h h
  | inr h =>
    have hn : (0 : R) ≤ -a := by
      have := neg_le_neg h
      rw [neg_zero] at this
      exact this
    have hmul := OrderedField.mul_nonneg hn hn
    rw [neg_mul_neg] at hmul
    exact hmul

theorem zero_le_one : (0 : R) ≤ 1 := by
  have h := sq_nonneg (1 : R)
  rw [OrderedField.one_mul] at h
  exact h

theorem zero_lt_one : (0 : R) < 1 := by
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨zero_le_one, ?_⟩
  intro h
  exact OrderedField.zero_ne_one (OrderedField.le_antisymm zero_le_one h)

theorem ofNatF_nonneg : ∀ n : Nat, (0 : R) ≤ ofNatF n
  | 0 => OrderedField.le_refl 0
  | 1 => zero_le_one
  | n + 2 =>
    have h := add_le_add (ofNatF_nonneg (n + 1)) zero_le_one
    by rw [add_zero] at h; exact h

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le] at h2 ⊢
  refine ⟨OrderedField.le_trans h1 h2.1, ?_⟩
  intro hca
  exact h2.2 (OrderedField.le_trans hca h1)

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le] at h1 ⊢
  refine ⟨OrderedField.le_trans h1.1 h2, ?_⟩
  intro hca
  exact h1.2 (OrderedField.le_trans h2 hca)

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [OrderedField.lt_iff_le_not_le] at h ⊢
  refine ⟨OrderedField.add_le_add_left a b c h.1, ?_⟩
  intro hba
  have h1 := OrderedField.add_le_add_left (c + b) (c + a) (-c) hba
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, OrderedField.add_left_neg,
      OrderedField.zero_add, OrderedField.zero_add] at h1
  exact h.2 h1

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : (0 : R) < a) (hb : (0 : R) ≤ b) : (0 : R) < a + b := by
  have h1 : (0 : R) + b < a + b := by
    rw [OrderedField.add_comm 0 b, OrderedField.add_comm a b]
    exact add_lt_add_left ha b
  rw [OrderedField.zero_add] at h1
  exact lt_of_le_of_lt hb h1

theorem ofNatF_pos : ∀ n : Nat, (0 : R) < ofNatF (n + 1)
  | 0 => zero_lt_one
  | n + 1 => add_pos_of_pos_of_nonneg (ofNatF_pos n) zero_le_one

theorem ne_zero_of_pos {a : R} (h : (0 : R) < a) : a ≠ 0 := by
  intro heq
  rw [heq, OrderedField.lt_iff_le_not_le] at h
  exact h.2 (OrderedField.le_refl 0)

theorem inv_pos {a : R} (ha : (0 : R) < a) : (0 : R) < OrderedField.inv a := by
  rw [OrderedField.lt_iff_le_not_le]
  have hne : a ≠ 0 := ne_zero_of_pos ha
  have hinv_ne : OrderedField.inv a ≠ 0 := by
    intro h0
    have h1 := OrderedField.mul_inv_cancel a hne
    rw [h0, mul_zero] at h1
    exact OrderedField.zero_ne_one h1
  cases OrderedField.le_total 0 (OrderedField.inv a) with
  | inl hge =>
    refine ⟨hge, ?_⟩
    intro hle
    exact hinv_ne (OrderedField.le_antisymm hle hge)
  | inr hle =>
    have hn : (0 : R) ≤ -(OrderedField.inv a) := by
      have := neg_le_neg hle
      rw [neg_zero] at this
      exact this
    have ha_ge : (0 : R) ≤ a := (OrderedField.lt_iff_le_not_le 0 a).mp ha |>.1
    have hprod := OrderedField.mul_nonneg ha_ge hn
    rw [mul_neg, OrderedField.mul_inv_cancel a hne] at hprod
    have h1 : (1 : R) ≤ 0 := by
      have := neg_le_neg hprod
      rw [neg_neg, neg_zero] at this
      exact this
    exact False.elim ((OrderedField.lt_iff_le_not_le 0 1).mp zero_lt_one |>.2 h1)

theorem mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b := by
  have ha_ge := (OrderedField.lt_iff_le_not_le 0 a).mp ha |>.1
  have hb_ge := (OrderedField.lt_iff_le_not_le 0 b).mp hb |>.1
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨OrderedField.mul_nonneg ha_ge hb_ge, ?_⟩
  intro hle
  have h0 : a * b = 0 := OrderedField.le_antisymm hle (OrderedField.mul_nonneg ha_ge hb_ge)
  have h1 : OrderedField.inv a * (a * b) = 0 := by rw [h0, mul_zero]
  rw [← OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv a) a,
      OrderedField.mul_inv_cancel a (ne_zero_of_pos ha), OrderedField.one_mul] at h1
  exact ne_zero_of_pos hb h1

theorem ofRatF_pos (num den : Nat) : (0 : R) < ofRatF (num + 1) (den + 1) :=
  mul_pos (ofNatF_pos num) (inv_pos (ofNatF_pos den))

theorem ofRatF_nonneg (num den : Nat) : (0 : R) ≤ ofRatF num (den + 1) :=
  OrderedField.mul_nonneg (ofNatF_nonneg num)
    ((OrderedField.lt_iff_le_not_le 0 _).mp (inv_pos (ofNatF_pos den)) |>.1)

theorem ofNatF_succ (n : Nat) : (ofNatF (n + 1) : R) = ofNatF n + 1 := by
  cases n with
  | zero => simp [ofNatF, OrderedField.zero_add]
  | succ k => rfl

theorem ofNatF_add (m n : Nat) : (ofNatF (m + n) : R) = ofNatF m + ofNatF n := by
  induction n with
  | zero => simp [ofNatF, add_zero]
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega, ofNatF_succ, ih, ofNatF_succ, OrderedField.add_assoc]

theorem ofNatF_mul (m n : Nat) : (ofNatF (m * n) : R) = ofNatF m * ofNatF n := by
  induction n with
  | zero => simp [ofNatF, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNatF_add, ih, ofNatF_succ, OrderedField.left_distrib, mul_one]

theorem ofRatF_eq_of_cross {a b c d : Nat} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : (ofRatF a b : R) = ofRatF c d := by
  have hb_pos : (0 : R) < ofNatF b := by
    cases b with | zero => contradiction | succ b' => exact ofNatF_pos b'
  have hd_pos : (0 : R) < ofNatF d := by
    cases d with | zero => contradiction | succ d' => exact ofNatF_pos d'
  have hbn : (ofNatF b : R) ≠ 0 := ne_zero_of_pos hb_pos
  have hdn : (ofNatF d : R) ≠ 0 := ne_zero_of_pos hd_pos
  have hmul : (ofNatF a : R) * ofNatF d = ofNatF c * ofNatF b := by
    rw [← ofNatF_mul, ← ofNatF_mul, h]
  unfold ofRatF
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc ofNatF a * OrderedField.inv (ofNatF b)
      = (ofNatF a * OrderedField.inv (ofNatF b)) * (ofNatF d * OrderedField.inv (ofNatF d)) := by
        rw [OrderedField.mul_inv_cancel _ hdn, mul_one]
    _ = ((ofNatF a * ofNatF d) * OrderedField.inv (ofNatF b)) * OrderedField.inv (ofNatF d) := by
        rw [← OrderedField.mul_assoc, OrderedField.mul_assoc (ofNatF a),
            OrderedField.mul_comm (OrderedField.inv (ofNatF b)) (ofNatF d),
            ← OrderedField.mul_assoc]
    _ = ((ofNatF c * ofNatF b) * OrderedField.inv (ofNatF b)) * OrderedField.inv (ofNatF d) := by
        rw [hmul]
    _ = (ofNatF c * (ofNatF b * OrderedField.inv (ofNatF b))) * OrderedField.inv (ofNatF d) := by
        rw [OrderedField.mul_assoc (ofNatF c)]
    _ = ofNatF c * OrderedField.inv (ofNatF d) := by
        rw [OrderedField.mul_inv_cancel _ hbn, mul_one]

theorem ofRatF_add {a b c d : Nat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (ofRatF a b : R) + ofRatF c d = ofRatF (a * d + c * b) (b * d) := by
  have hb_pos : (0 : R) < ofNatF b := by
    cases b with | zero => contradiction | succ b' => exact ofNatF_pos b'
  have hd_pos : (0 : R) < ofNatF d := by
    cases d with | zero => contradiction | succ d' => exact ofNatF_pos d'
  have hbn : (ofNatF b : R) ≠ 0 := ne_zero_of_pos hb_pos
  have hdn : (ofNatF d : R) ≠ 0 := ne_zero_of_pos hd_pos
  have hbdn : (ofNatF (b * d) : R) ≠ 0 := by
    rw [ofNatF_mul]; exact ne_zero_of_pos (mul_pos hb_pos hd_pos)
  have hcancel : ∀ x y : R, x * ofNatF (b * d) = y * ofNatF (b * d) → x = y := by
    intro x y hxy
    have h1 := congrArg (· * OrderedField.inv (ofNatF (b * d))) hxy
    rw [OrderedField.mul_assoc, OrderedField.mul_assoc,
        OrderedField.mul_inv_cancel _ hbdn, mul_one, mul_one] at h1
    exact h1
  apply hcancel
  unfold ofRatF
  rw [right_distrib, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  rw [OrderedField.mul_assoc (ofNatF (a * d + c * b)),
      OrderedField.mul_comm (OrderedField.inv (ofNatF (b * d))) (ofNatF (b * d)),
      OrderedField.mul_inv_cancel _ hbdn, mul_one]
  rw [ofNatF_mul b d, ofNatF_add, ofNatF_mul a d, ofNatF_mul c b]
  have h1 : (ofNatF a * OrderedField.inv (ofNatF b)) * (ofNatF b * ofNatF d) = (ofNatF a : R) * ofNatF d := by
    calc (ofNatF a * OrderedField.inv (ofNatF b)) * (ofNatF b * ofNatF d)
        = (ofNatF a * (OrderedField.inv (ofNatF b) * ofNatF b)) * ofNatF d := by
          rw [← OrderedField.mul_assoc, OrderedField.mul_assoc (ofNatF a)]
      _ = ofNatF a * ofNatF d := by
          rw [OrderedField.mul_comm (OrderedField.inv (ofNatF b)), OrderedField.mul_inv_cancel _ hbn, mul_one]
  have h2 : (ofNatF c * OrderedField.inv (ofNatF d)) * (ofNatF b * ofNatF d) = (ofNatF c : R) * ofNatF b := by
    calc (ofNatF c * OrderedField.inv (ofNatF d)) * (ofNatF b * ofNatF d)
        = (ofNatF c * (OrderedField.inv (ofNatF d) * ofNatF d)) * ofNatF b := by
          rw [OrderedField.mul_comm (ofNatF b) (ofNatF d), ← OrderedField.mul_assoc,
              OrderedField.mul_assoc (ofNatF c)]
      _ = ofNatF c * ofNatF b := by
          rw [OrderedField.mul_comm (OrderedField.inv (ofNatF d)), OrderedField.mul_inv_cancel _ hdn, mul_one]
  rw [h1, h2]

theorem ofRatF_mul {a b c d : Nat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (ofRatF a b : R) * ofRatF c d = ofRatF (a * c) (b * d) := by
  have hb_pos : (0 : R) < ofNatF b := by
    cases b with | zero => contradiction | succ b' => exact ofNatF_pos b'
  have hd_pos : (0 : R) < ofNatF d := by
    cases d with | zero => contradiction | succ d' => exact ofNatF_pos d'
  have hbn : (ofNatF b : R) ≠ 0 := ne_zero_of_pos hb_pos
  have hdn : (ofNatF d : R) ≠ 0 := ne_zero_of_pos hd_pos
  have hbdn : (ofNatF (b * d) : R) ≠ 0 := by
    rw [ofNatF_mul]; exact ne_zero_of_pos (mul_pos hb_pos hd_pos)
  have hcancel : ∀ x y : R, x * ofNatF (b * d) = y * ofNatF (b * d) → x = y := by
    intro x y hxy
    have h1 := congrArg (· * OrderedField.inv (ofNatF (b * d))) hxy
    rw [OrderedField.mul_assoc, OrderedField.mul_assoc,
        OrderedField.mul_inv_cancel _ hbdn, mul_one, mul_one] at h1
    exact h1
  apply hcancel
  unfold ofRatF
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  rw [OrderedField.mul_assoc (ofNatF (a * c)),
      OrderedField.mul_comm (OrderedField.inv (ofNatF (b * d))) (ofNatF (b * d)),
      OrderedField.mul_inv_cancel _ hbdn, mul_one, ofNatF_mul a c, ofNatF_mul b d]
  calc (ofNatF a * OrderedField.inv (ofNatF b)) * (ofNatF c * OrderedField.inv (ofNatF d)) * (ofNatF b * ofNatF d)
      = ((ofNatF a * (OrderedField.inv (ofNatF b) * ofNatF b)) *
         (ofNatF c * (OrderedField.inv (ofNatF d) * ofNatF d))) := by
        rw [OrderedField.mul_assoc (ofNatF a * OrderedField.inv (ofNatF b))]
        rw [OrderedField.mul_assoc (ofNatF c) (OrderedField.inv (ofNatF d))]
        rw [OrderedField.mul_comm (ofNatF b) (ofNatF d)]
        rw [← OrderedField.mul_assoc (OrderedField.inv (ofNatF d)) (ofNatF d) (ofNatF b)]
        rw [OrderedField.mul_comm (OrderedField.inv (ofNatF d) * ofNatF d) (ofNatF b)]
        rw [← OrderedField.mul_assoc (ofNatF c) (ofNatF b)]
        rw [OrderedField.mul_comm (ofNatF c) (ofNatF b)]
        rw [OrderedField.mul_assoc (ofNatF b) (ofNatF c)]
        rw [← OrderedField.mul_assoc (ofNatF a * OrderedField.inv (ofNatF b)) (ofNatF b)]
        rw [OrderedField.mul_assoc (ofNatF a) (OrderedField.inv (ofNatF b)) (ofNatF b)]
    _ = ofNatF a * ofNatF c := by
        rw [OrderedField.mul_comm (OrderedField.inv (ofNatF b)), OrderedField.mul_inv_cancel _ hbn,
            OrderedField.mul_comm (OrderedField.inv (ofNatF d)), OrderedField.mul_inv_cancel _ hdn,
            mul_one, mul_one]

theorem ofRatF_le_of_cross {a b c d : Nat} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d ≤ c * b) : (ofRatF a b : R) ≤ ofRatF c d := by
  have hb_pos : (0 : R) < ofNatF b := by
    cases b with | zero => contradiction | succ b' => exact ofNatF_pos b'
  have hd_pos : (0 : R) < ofNatF d := by
    cases d with | zero => contradiction | succ d' => exact ofNatF_pos d'
  have hinv_b : (0 : R) ≤ OrderedField.inv (ofNatF b) :=
    (OrderedField.lt_iff_le_not_le 0 _).mp (inv_pos hb_pos) |>.1
  have hinv_d : (0 : R) ≤ OrderedField.inv (ofNatF d) :=
    (OrderedField.lt_iff_le_not_le 0 _).mp (inv_pos hd_pos) |>.1
  have hnat_le : (ofNatF (a * d) : R) ≤ ofNatF (c * b) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk, ofNatF_add]
    have h0 := OrderedField.add_le_add_left (0 : R) (ofNatF k) (ofNatF (a * d)) (ofNatF_nonneg k)
    rw [add_zero] at h0
    exact h0
  rw [ofNatF_mul, ofNatF_mul] at hnat_le
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnat_le hinv_b) hinv_d
  have hbn : (ofNatF b : R) ≠ 0 := ne_zero_of_pos hb_pos
  have hdn : (ofNatF d : R) ≠ 0 := ne_zero_of_pos hd_pos
  have hlhs : ((ofNatF a : R) * ofNatF d) * OrderedField.inv (ofNatF b) * OrderedField.inv (ofNatF d) = ofRatF a b := by
    unfold ofRatF; rw [div_eq_mul_inv]
    calc (ofNatF a * ofNatF d) * OrderedField.inv (ofNatF b) * OrderedField.inv (ofNatF d)
        = (ofNatF a * (ofNatF d * OrderedField.inv (ofNatF d))) * OrderedField.inv (ofNatF b) := by
          rw [OrderedField.mul_assoc (ofNatF a * ofNatF d), OrderedField.mul_comm (OrderedField.inv (ofNatF b)) (OrderedField.inv (ofNatF d)),
              ← OrderedField.mul_assoc (ofNatF a * ofNatF d), OrderedField.mul_assoc (ofNatF a) (ofNatF d)]
      _ = ofNatF a * OrderedField.inv (ofNatF b) := by rw [OrderedField.mul_inv_cancel _ hdn, mul_one]
  have hrhs : ((ofNatF c : R) * ofNatF b) * OrderedField.inv (ofNatF b) * OrderedField.inv (ofNatF d) = ofRatF c d := by
    unfold ofRatF; rw [div_eq_mul_inv]
    rw [OrderedField.mul_assoc (ofNatF c), OrderedField.mul_inv_cancel _ hbn, mul_one]
  rw [hlhs, hrhs] at h1
  exact h1

theorem inv_one : (OrderedField.inv (1 : R)) = 1 := by
  have hc := OrderedField.mul_inv_cancel (1 : R) (ne_zero_of_pos zero_lt_one)
  rw [OrderedField.one_mul] at hc
  exact hc

theorem ofRatF_one (n : Nat) : (ofRatF n 1 : R) = ofNatF n := by
  unfold ofRatF
  rw [div_eq_mul_inv]
  change ofNatF n * OrderedField.inv (1 : R) = ofNatF n
  rw [inv_one, mul_one]

theorem one_eq_ofRatF : (1 : R) = ofRatF 1 1 := (ofRatF_one 1).symm

end OrderedFieldLemmas

/- Constructive exact rational consistency model for OrderedField (den : Int, 0 < den) -/
structure RawRat where
  num : Int
  den : Int
  den_pos : 0 < den

def RawRat.equiv (x y : RawRat) : Prop :=
  x.num * y.den = y.num * x.den

theorem RawRat.equiv_refl (x : RawRat) : RawRat.equiv x x := rfl
theorem RawRat.equiv_symm {x y : RawRat} (h : RawRat.equiv x y) : RawRat.equiv y x := h.symm

theorem RawRat.equiv_trans {x y z : RawRat} (h1 : RawRat.equiv x y) (h2 : RawRat.equiv y z) :
    RawRat.equiv x z := by
  unfold RawRat.equiv at *
  have hy : y.den ≠ 0 := by have := y.den_pos; omega
  have hmul : x.num * z.den * y.den = z.num * x.den * y.den := by
    calc x.num * z.den * y.den
        = (x.num * y.den) * z.den := Int.mul_right_comm _ _ _
      _ = (y.num * x.den) * z.den := by rw [h1]
      _ = (y.num * z.den) * x.den := Int.mul_right_comm _ _ _
      _ = (z.num * y.den) * x.den := by rw [h2]
      _ = z.num * x.den * y.den := Int.mul_right_comm _ _ _
  exact Int.eq_of_mul_eq_mul_right hy hmul

instance rawRatSetoid : Setoid RawRat where
  r := RawRat.equiv
  iseqv := ⟨RawRat.equiv_refl, RawRat.equiv_symm, RawRat.equiv_trans⟩

def ExactRat : Type := Quotient rawRatSetoid

private def rawAdd (x y : RawRat) : RawRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

private def rawNeg (x : RawRat) : RawRat :=
  ⟨-x.num, x.den, x.den_pos⟩

private def rawMul (x y : RawRat) : RawRat :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

private def rawInv (x : RawRat) : RawRat :=
  if h : 0 < x.num then ⟨x.den, x.num, h⟩
  else if h2 : x.num < 0 then ⟨-x.den, -x.num, by omega⟩
  else ⟨0, 1, by decide⟩

private def rawLe (x y : RawRat) : Prop :=
  x.num * y.den ≤ y.num * x.den

private theorem rawAdd_resp {x₁ x₂ y₁ y₂ : RawRat}
    (hx : RawRat.equiv x₁ x₂) (hy : RawRat.equiv y₁ y₂) :
    RawRat.equiv (rawAdd x₁ y₁) (rawAdd x₂ y₂) := by
  unfold RawRat.equiv rawAdd at *; dsimp
  rw [Int.add_mul, Int.add_mul]
  have e1 : x₁.num * y₁.den * (x₂.den * y₂.den) = (x₁.num * x₂.den) * (y₁.den * y₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e2 : x₂.num * y₂.den * (x₁.den * y₁.den) = (x₂.num * x₁.den) * (y₁.den * y₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e3 : y₁.num * x₁.den * (x₂.den * y₂.den) = (y₁.num * y₂.den) * (x₁.den * x₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e4 : y₂.num * x₂.den * (x₁.den * y₁.den) = (y₂.num * y₁.den) * (x₁.den * x₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2, e3, e4, hx, hy]

private theorem rawNeg_resp {x₁ x₂ : RawRat} (hx : RawRat.equiv x₁ x₂) :
    RawRat.equiv (rawNeg x₁) (rawNeg x₂) := by
  unfold RawRat.equiv rawNeg at *; dsimp
  rw [Int.neg_mul, Int.neg_mul, hx]

private theorem rawMul_resp {x₁ x₂ y₁ y₂ : RawRat}
    (hx : RawRat.equiv x₁ x₂) (hy : RawRat.equiv y₁ y₂) :
    RawRat.equiv (rawMul x₁ y₁) (rawMul x₂ y₂) := by
  unfold RawRat.equiv rawMul at *; dsimp
  have e1 : x₁.num * y₁.num * (x₂.den * y₂.den) = (x₁.num * x₂.den) * (y₁.num * y₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e2 : x₂.num * y₂.num * (x₁.den * y₁.den) = (x₂.num * x₁.den) * (y₂.num * y₁.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2, hx, hy]

private theorem rawInv_resp {x₁ x₂ : RawRat} (hx : RawRat.equiv x₁ x₂) :
    RawRat.equiv (rawInv x₁) (rawInv x₂) := by
  unfold RawRat.equiv rawInv at *
  by_cases hp1 : 0 < x₁.num
  · have hp2 : 0 < x₂.num := by
      have hpos : 0 < x₁.num * x₂.den := Int.mul_pos hp1 x₂.den_pos
      rw [hx] at hpos
      by_cases h : 0 < x₂.num
      · exact h
      · have hle : x₂.num ≤ 0 := by omega
        have : x₂.num * x₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt x₁.den_pos)
        omega
    simp only [hp1, hp2, ↓reduceDIte]
    rw [Int.mul_comm x₁.den x₂.num, Int.mul_comm x₂.den x₁.num, hx]
  · by_cases hn1 : x₁.num < 0
    · have hn2 : x₂.num < 0 := by
        have hneg : x₁.num * x₂.den < 0 := Int.mul_neg_of_neg_of_pos hn1 x₂.den_pos
        rw [hx] at hneg
        by_cases h : x₂.num < 0
        · exact h
        · have hge : 0 ≤ x₂.num := by omega
          have : 0 ≤ x₂.num * x₁.den := Int.mul_nonneg hge (Int.le_of_lt x₁.den_pos)
          omega
      have hp2 : ¬ (0 < x₂.num) := by omega
      simp only [hp1, hp2, hn1, hn2, ↓reduceDIte]
      rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg, Int.neg_neg, Int.neg_neg,
          Int.mul_comm x₁.den x₂.num, Int.mul_comm x₂.den x₁.num, hx]
    · have hz1 : x₁.num = 0 := by omega
      have hz2 : x₂.num = 0 := by
        rw [hz1, Int.zero_mul] at hx
        have hd : x₁.den ≠ 0 := by have := x₁.den_pos; omega
        exact (Int.mul_eq_zero.mp hx.symm).resolve_right hd
      have hp2 : ¬ (0 < x₂.num) := by omega
      have hn2 : ¬ (x₂.num < 0) := by omega
      simp [hp1, hp2, hn1, hn2]

private theorem rawLe_resp {x₁ x₂ y₁ y₂ : RawRat}
    (hx : RawRat.equiv x₁ x₂) (hy : RawRat.equiv y₁ y₂) :
    rawLe x₁ y₁ = rawLe x₂ y₂ := by
  apply propext
  unfold rawLe RawRat.equiv at *
  have hiff : ∀ a b c : Int, 0 < c → (a ≤ b ↔ a * c ≤ b * c) := fun a b c hc =>
    ⟨fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hc),
     fun h => Int.le_of_mul_le_mul_right h hc⟩
  rw [hiff _ _ (x₂.den * y₂.den) (Int.mul_pos x₂.den_pos y₂.den_pos),
      hiff (x₂.num * y₂.den) (y₂.num * x₂.den) (x₁.den * y₁.den) (Int.mul_pos x₁.den_pos y₁.den_pos)]
  have e1 : x₁.num * y₁.den * (x₂.den * y₂.den) = (x₁.num * x₂.den) * (y₁.den * y₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e2 : x₂.num * y₂.den * (x₁.den * y₁.den) = (x₂.num * x₁.den) * (y₁.den * y₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e3 : y₁.num * x₁.den * (x₂.den * y₂.den) = (y₁.num * y₂.den) * (x₁.den * x₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  have e4 : y₂.num * x₂.den * (x₁.den * y₁.den) = (y₂.num * y₁.den) * (x₁.den * x₂.den) := by
    simp [Int.mul_comm, Int.mul_left_comm]
  rw [e1, e2, e3, e4, hx, hy]

instance : Zero ExactRat := ⟨Quotient.mk rawRatSetoid ⟨0, 1, by decide⟩⟩
instance : One ExactRat := ⟨Quotient.mk rawRatSetoid ⟨1, 1, by decide⟩⟩
instance : Add ExactRat := ⟨Quotient.lift₂ (fun x y => Quotient.mk rawRatSetoid (rawAdd x y))
  (fun _ _ _ _ hx hy => Quotient.sound (rawAdd_resp hx hy))⟩
instance : Neg ExactRat := ⟨Quotient.lift (fun x => Quotient.mk rawRatSetoid (rawNeg x))
  (fun _ _ hx => Quotient.sound (rawNeg_resp hx))⟩
instance : Mul ExactRat := ⟨Quotient.lift₂ (fun x y => Quotient.mk rawRatSetoid (rawMul x y))
  (fun _ _ _ _ hx hy => Quotient.sound (rawMul_resp hx hy))⟩
instance : LE ExactRat := ⟨Quotient.lift₂ rawLe (fun _ _ _ _ hx hy => rawLe_resp hx hy)⟩
instance : LT ExactRat := ⟨fun a b => a ≤ b ∧ ¬ (b ≤ a)⟩

def ExactRat.inv : ExactRat → ExactRat :=
  Quotient.lift (fun x => Quotient.mk rawRatSetoid (rawInv x))
    (fun _ _ hx => Quotient.sound (rawInv_resp hx))

instance : OrderedField ExactRat where
  inv := ExactRat.inv
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound; change RawRat.equiv (rawAdd (rawAdd a b) c) (rawAdd a (rawAdd b c))
    unfold RawRat.equiv rawAdd; dsimp
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have e1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
              a.num * (b.den * c.den) * (a.den * b.den * c.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    have e2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
              b.num * c.den * a.den * (a.den * b.den * c.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    have e3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
              c.num * b.den * a.den * (a.den * b.den * c.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, e3, Int.add_assoc, ← Int.add_mul, ← Int.add_mul (b.num * c.den)]
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound; change RawRat.equiv (rawAdd a b) (rawAdd b a)
    unfold RawRat.equiv rawAdd; dsimp
    rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den]
  zero_add := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound; change RawRat.equiv (rawAdd ⟨0, 1, _⟩ a) a
    unfold RawRat.equiv rawAdd; dsimp
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_left_neg := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound; change RawRat.equiv (rawAdd (rawNeg a) a) ⟨0, 1, _⟩
    unfold RawRat.equiv rawAdd rawNeg; dsimp
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound; change RawRat.equiv (rawMul (rawMul a b) c) (rawMul a (rawMul b c))
    unfold RawRat.equiv rawMul; dsimp
    rw [Int.mul_assoc a.num, Int.mul_assoc a.den]
  mul_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound; change RawRat.equiv (rawMul a b) (rawMul b a)
    unfold RawRat.equiv rawMul; dsimp
    rw [Int.mul_comm a.num b.num, Int.mul_comm a.den b.den]
  one_mul := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound; change RawRat.equiv (rawMul ⟨1, 1, _⟩ a) a
    unfold RawRat.equiv rawMul; dsimp
    rw [Int.one_mul, Int.one_mul]
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound; change RawRat.equiv (rawMul a (rawAdd b c)) (rawAdd (rawMul a b) (rawMul a c))
    unfold RawRat.equiv rawAdd rawMul; dsimp
    rw [Int.mul_add, Int.add_mul, Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
  mul_inv_cancel := fun x hx => Quotient.inductionOn x (fun a ha => by
    apply Quotient.sound; change RawRat.equiv (rawMul a (rawInv a)) ⟨1, 1, _⟩
    unfold RawRat.equiv rawMul rawInv; dsimp
    have hne : a.num ≠ 0 := by
      intro h0; apply ha; apply Quotient.sound; change RawRat.equiv a ⟨0, 1, _⟩; unfold RawRat.equiv; dsimp; rw [h0]; simp
    by_cases h1 : 0 < a.num
    · simp [h1, Int.mul_comm]
    · have h2 : a.num < 0 := by omega
      simp [h1, h2, Int.mul_neg, Int.mul_comm]) hx
  zero_ne_one := by
    intro h
    have he : RawRat.equiv ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ := Quotient.exact h
    unfold RawRat.equiv at he; dsimp at he; omega
  le_refl := fun x => Quotient.inductionOn x fun _ => Int.le_refl _
  le_trans := fun {x y z} hxy hyz => Quotient.inductionOn₃ x y z (fun a b c h1 h2 => by
    change rawLe a b at h1; change rawLe b c at h2; change rawLe a c
    unfold rawLe at h1 h2 ⊢
    have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_pos)
    have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.den_pos)
    have mid : b.num * a.den * c.den = b.num * c.den * a.den := Int.mul_right_comm _ _ _
    have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
      rw [Int.mul_right_comm a.num c.den b.den, Int.mul_right_comm c.num a.den b.den]
      exact Int.le_trans h1' (mid ▸ h2')
    exact Int.le_of_mul_le_mul_right h3 b.den_pos) hxy hyz
  le_antisymm := fun {x y} hxy hyx => Quotient.inductionOn₂ x y (fun a b h1 h2 => by
    apply Quotient.sound; change RawRat.equiv a b; unfold RawRat.equiv
    change rawLe a b at h1; change rawLe b a at h2; unfold rawLe at h1 h2
    exact Int.le_antisymm h1 h2) hxy hyx
  le_total := fun x y => Quotient.inductionOn₂ x y fun _ _ => Int.le_total _ _
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun x y z h => Quotient.inductionOn₃ x y z (fun a b c h1 => by
    change rawLe a b at h1; change rawLe (rawAdd c a) (rawAdd c b)
    unfold rawLe at h1 ⊢; unfold rawAdd; dsimp
    have h1' : a.num * b.den * (c.den * c.den) ≤ b.num * a.den * (c.den * c.den) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos c.den_pos c.den_pos))
    have e1 : (c.num * a.den + a.num * c.den) * (c.den * b.den) =
              c.num * a.den * c.den * b.den + a.num * b.den * (c.den * c.den) := by
      rw [Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
    have e2 : (c.num * b.den + b.num * c.den) * (c.den * a.den) =
              c.num * a.den * c.den * b.den + b.num * a.den * (c.den * c.den) := by
      rw [Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2]
    exact Int.add_le_add_left h1' _) h
  mul_nonneg := fun {x y} hx hy => Quotient.inductionOn₂ x y (fun a b h1 h2 => by
    change rawLe ⟨0, 1, _⟩ a at h1; change rawLe ⟨0, 1, _⟩ b at h2; change rawLe ⟨0, 1, _⟩ (rawMul a b)
    unfold rawLe at h1 h2 ⊢; unfold rawMul; dsimp at h1 h2 ⊢
    rw [Int.zero_mul, Int.mul_one] at h1 h2 ⊢
    exact Int.mul_nonneg h1 h2) hx hy

end PolyaEffectiveK0
