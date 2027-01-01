import ChargeLimit.SignedRates

/-! A two-scale interpolation lemma for finite-volume secants with an independent zero-probe value. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle.Matching

variable {F : ℝ → ℝ} {m L e u r K C B t d R : ℝ}


/-- The small-probe estimate is allowed to deteriorate cubically in the volume.
The other estimate can have a negative second power of the probe. -/
structure Pair (F : ℝ → ℝ) (d m L e r K C B : ℝ) : Prop where
  volume : 1 ≤ m
  length : 0 ≤ L
  scale : 0 ≤ e
  k : 0 < K
  c : 0 < C
  b : 0 < B
  near : ∀ t : ℝ, t ≠ 0 → |t| * (m*L) < r → |F t - d| ≤ B * (m*L)^3 * |t|
  far : ∀ t : ℝ, t ≠ 0 → |t| * L < r → |F t| ≤ K*e/t^2 + C * (|t| * L) * L^2

structure Scale (m e r u : ℝ) : Prop where
  pos : 0 < u
  small : u < r
  ok : m^6 * e ≤ u^3

variable (h : Pair F d m L e r K C B) (s : Scale m e r u)

include s in
lemma reduce (hR : 0 ≤ R) (hm : 1 ≤ m) (ht : m^3 * (|t| * R) ≤ u) :
    |t| * (m * R) < r ∧ |t| * R < r := by
  have h0 : 0 ≤ |t| * R := mul_nonneg (abs_nonneg _) hR
  have h1 := ((mul_le_mul_of_nonneg_right (le_self_pow₀ hm (by decide : (3:ℕ) ≠ 0))
    h0).trans ht).trans_lt s.small
  exact ⟨by rwa [mul_left_comm] at h1,
    (le_mul_of_one_le_left h0 hm).trans_lt h1⟩

include s in
lemma reduce_cost (hm : 1 ≤ m) (ht : t ≠ 0) (hu : u ≤ m^3 * (|t| * R)) (hK : 0 ≤ K) :
    K*e/t^2 ≤ K*u*R^2 := by
  have he := s.ok.trans (le_of_eq (pow_succ u 2))
  have hu' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.pos.le hu 2) s.pos.le
  rw [mul_pow,mul_pow,← pow_mul,sq_abs] at hu'
  have h1 : e ≤ u * R^2 * t^2 := by
    apply (mul_le_mul_iff_right₀ (pow_pos (zero_lt_one.trans_le hm) 6)).mp
    exact (he.trans hu').trans_eq (by ring)
  rw [div_le_iff₀ (sq_pos_of_ne_zero ht)]
  exact (mul_le_mul_of_nonneg_left h1 hK).trans_eq (by ring)

include h s in
lemma reduce_near (ht : t ≠ 0) (hu : m^3 * (|t| * L) ≤ u) :
    |F t - d| ≤ B*u*L^2 := by
  have ha := h.near t ht (reduce s h.length h.volume hu).1
  exact ha.trans (le_trans (le_of_eq (by ring : B * (m*L)^3 * |t| =
    B * (m^3 * (|t| * L)) * L^2)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu h.b.le) (sq_nonneg _)))

end ChargeLimit.Saddle.Matching
