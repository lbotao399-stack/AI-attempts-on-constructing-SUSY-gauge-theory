import XuGap.WardMassOrderFubini

/-!
# A lower bound for the comparison by the fourth power of common mass
-/

noncomputable section
open MeasureTheory
namespace XuGap.WardMassOrder

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {p q f : X → ℝ} {c : ℝ}

theorem cross_lower (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hf : Measurable f) (hc : 0 ≤ c)
    (pi : Integrable p μ) (qi : Integrable q μ) (mi : Integrable (middle p q) μ)
    (hd : 0 < (∫ x, p x ∂μ) * (∫ y, q y ∂μ)) :
    (∫ x, middle p q x ∂μ)^4 ≤
      4 * crossing μ p q f c * ((∫ x, p x ∂μ) * (∫ y, q y ∂μ)) :=
  optimize_mixed hd (cross_nn μ hp hq f c) (mixed_tangent hp hq hf hc pi qi mi)

theorem normalized_lower (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hf : Measurable f) (hc : 0 ≤ c)
    (pi : Integrable p μ) (qi : Integrable q μ) (mi : Integrable (middle p q) μ)
    {D : ℝ} (hd : 0 < D) (he : D = (∫ x, p x ∂μ) * (∫ y, q y ∂μ)) :
    ((∫ x, middle p q x ∂μ) / Real.sqrt D)^4 / 4 ≤ crossing μ p q f c / D := by
  have h := cross_lower hp hq hf hc pi qi mi (he ▸ hd)
  rw [← he] at h
  rw [div_pow,show (4:ℕ) = 2*2 by decide, pow_mul (Real.sqrt D),Real.sq_sqrt hd.le,
    div_div,div_le_div_iff₀ (by positivity) hd]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_right h hd.le]

#print axioms XuGap.WardMassOrder.cross_lower
#print axioms XuGap.WardMassOrder.normalized_lower

end XuGap.WardMassOrder
