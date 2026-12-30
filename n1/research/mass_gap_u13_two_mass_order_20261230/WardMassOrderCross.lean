import XuGap.WardMassOrderCompare

/-!
# The comparison probability is bounded by one product of exponential moments
-/

noncomputable section
open MeasureTheory
namespace XuGap.WardMassOrder

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {p q f : X → ℝ} {c : ℝ}

theorem cross_le (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hf : Measurable f)
    (pi : Integrable p μ) (qi : Integrable q μ)
    (pp : Integrable (fun x => p x * Real.exp (f x)) μ)
    (qq : Integrable (fun x => q x * Real.exp (-f x)) μ) (c : ℝ) :
    crossing μ p q f c ≤ Real.exp c *
      ((∫ x, p x * Real.exp (f x) ∂μ) * (∫ y, q y * Real.exp (-f y) ∂μ)) := by
  have h := integral_mono (hit_integrable pi qi hf c)
    ((pp.mul_prod qq).const_mul (Real.exp c)) (hit_upper hp hq f c)
  rw [← integral_prod_mul,← integral_const_mul]
  exact h

theorem cross_nn (μ : Measure X) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (f : X → ℝ) (c : ℝ) : 0 ≤ crossing μ p q f c := by
  apply integral_nonneg
  intro z
  rw [hit_at]
  split
  · exact mul_nonneg (hp _) (hq _)
  · exact le_rfl

#print axioms XuGap.WardMassOrder.cross_le
#print axioms XuGap.WardMassOrder.cross_nn

end XuGap.WardMassOrder
