import TargetLocalNoise.ChangingDensity

/-! The leading variation uses only the density at the origin. No integrability of the bare derivative envelope on the zero-noise event is needed. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {B V K : Ω → ℝ} {a : ℝ}
def joint (B V K : Ω → ℝ) (w : Ω) := (B w + V w) * loss (K w)

def total (a : ℝ) (B V K : Ω → ℝ) (w : Ω) := allowance (B w) (V w) (a*K w)

theorem cost_variation {b v x : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (ha : 0 ≤ a) :
    0 ≤ allowance b v (a*x) ∧
    allowance b v (a*x) ≤ b + a * ((b+v)*loss x) ∧
    allowance b v (a*x) * loss x ≤ (b+v)*loss x := by
  have he : x ≤ loss x :=
    le_mul_of_one_le_right hx (one_le_pow₀ (by linarith))
  have hh := loss_pos hx
  unfold allowance
  refine ⟨add_nonneg hb (mul_nonneg (le_min (mul_nonneg ha hx) zero_le_one) hv),?_,?_⟩
  · refine add_le_add_right ((mul_le_mul_of_nonneg_right (min_le_left (a*x) 1) hv).trans ?_) _
    rw [mul_comm (a*x), ← mul_assoc, mul_comm v a,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (le_add_of_nonneg_left hb) he hx (add_nonneg hb hv)) ha
  · exact mul_le_mul_of_nonneg_right (add_le_add_right
      (mul_le_of_le_one_left hv (min_le_right _ _)) _) hh

theorem total_measurable (hb : Integrable B μ) (hv : AEMeasurable V μ) (hk : AEMeasurable K μ)
    (a : ℝ) : AEMeasurable (total a B V K) μ :=
  hb.aemeasurable.add (((aemeasurable_const.mul hk).min aemeasurable_const).mul hv)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.joint
#print axioms TargetLocalNoise.total
#print axioms TargetLocalNoise.cost_variation
#print axioms TargetLocalNoise.total_measurable
