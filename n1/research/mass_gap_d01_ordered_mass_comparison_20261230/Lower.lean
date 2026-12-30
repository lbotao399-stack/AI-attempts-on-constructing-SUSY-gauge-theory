import OrderedMass.Kernel

/-! Interior nonvanishing from the absolute mean, with no condition on boundary zeros. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Metric
variable {R A B : ℝ} {w : ℂ} {p q : ℂ → ℂ}

structure Cap (R A : ℝ) (f : ℂ → ℂ) : Prop where
  regular : DiffContOnCl ℂ f (ball 0 R)
  mean : angular R f ≤ A

theorem Cap.nonneg (h : Cap R A p) : 0 ≤ A :=
  (angular_nonneg _ _).trans h.mean

theorem Cap.center (h : Cap R A p) (hR : 0 < R) : ‖p 0‖ ≤ A :=
  (mean_center hR h.regular).trans h.mean

theorem Cap.difference (h : Cap R A p) (hw : ‖w‖ < R) :
    ‖p w - p 0‖ ≤ ‖w‖ / (R - ‖w‖) * A :=
  (angular_difference hw h.regular).trans <|
    mul_le_mul_of_nonneg_left h.mean (div_nonneg (norm_nonneg _) (sub_pos.mpr hw).le)

theorem Cap.slope (h : Cap R A p) (hR : 2 ≤ R) :
    ‖p 1 - p 0‖ ≤ 2 / R * A :=
  (angular_step hR h.regular).trans (mul_le_mul_of_nonneg_left h.mean (by
    have : 0 < R := by linarith
    positivity))

theorem Cap.lower (h : Cap R B q) (h0 : q 0 = 1) (hw : ‖w‖ < R)
    (hB : 2 * ‖w‖ * B ≤ R - ‖w‖) : 1 / 2 ≤ ‖q w‖ := by
  have h₁ := h.difference hw
  have h₂ : ‖w‖ / (R - ‖w‖) * B ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hw)]
    linarith
  have h₃ := norm_sub_norm_le (q 0) (q w)
  rw [norm_sub_rev, h0, norm_one] at h₃
  rw [h0] at h₁
  linarith

theorem Cap.at_one (h : Cap R B q) (h0 : q 0 = 1) (hR : 2 ≤ R)
    (hB : 4 * B ≤ R) : 1 / 2 ≤ ‖q 1‖ := by
  apply h.lower h0
  · rw [norm_one]; linarith
  · rw [norm_one]; linarith

#print axioms OrderedMass.Cap
#print axioms OrderedMass.Cap.nonneg
#print axioms OrderedMass.Cap.center
#print axioms OrderedMass.Cap.difference
#print axioms OrderedMass.Cap.slope
#print axioms OrderedMass.Cap.lower
#print axioms OrderedMass.Cap.at_one

end OrderedMass
end
