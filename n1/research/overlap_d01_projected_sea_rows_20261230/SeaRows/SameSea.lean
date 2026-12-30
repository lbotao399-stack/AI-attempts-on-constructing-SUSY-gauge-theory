import SeaRows.Average

/-! The two-source price and the variation use a single copy of the same positive sea weight. The second row may be correlated with the first. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]

open MeasureTheory
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

def total (s : ActualU1ResidualStage) (f g : Family s) :=
  bracket s (fun U => variation U (center U s.mass) (f U) (g U))

def budget (s : ActualU1ResidualStage) (f : Family s) :=
  bracket s (fun U => power U s.mass (f U))

def second (s : ActualU1ResidualStage) (g : Family s) :=
  bracket s (fun U => ‖col (g U)‖ ^ 2)

include hs in
theorem total_sq {f g : Family s} (hf : Continuous f) (hg : Continuous g) :
    s.mass * total s f g ^ 2 ≤ budget s f * second s g := by
  unfold total budget second
  apply average_sq hs
  · exact variation_integrable hs (fun _ h => center_at h) (fun _ h => energy_center h)
      (fun _ h => center_bound h) hf hg
  · exact power_integrable hs hf
  · exact mass_integrable hg
  · exact fun _ h => power_nonneg h _
  · exact fun _ _ => sq_nonneg _
  exact fun _ h => price_sq h _ _

include hs in
theorem budget_nonneg (f : Family s) : 0 ≤ budget s f := by
  apply div_nonneg _ (stage_positive s hs).le
  apply integral_nonneg
  intro U
  change 0 ≤ sea s U * power U s.mass (f U)
  by_cases he : sea s U = 0
  · rw [he,zero_mul]
  exact mul_nonneg (sea_nonneg s hs U) (power_nonneg (sea_active s hs he) _)

include hs in
theorem second_bound {g : Family s} (hg : Continuous g) {H : ℝ}
    (hH : ∀ U, Active s.reference.beta U s.mass → ‖col (g U)‖ ≤ H) :
    second s g ≤ H^2 := by
  apply (div_le_iff₀ (stage_positive s hs)).mpr
  rw [← sea_total,← integral_const_mul]
  apply integral_mono (mass_integrable hg) ((sea_integrable s).const_mul _)
  intro U
  by_cases he : sea s U = 0
  · simp [he]
  change sea s U * ‖col (g U)‖^2 ≤ H^2 * sea s U
  rw [mul_comm (H^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (hH U (sea_active s hs he)) _) (sea_nonneg s hs _)

include hs in
theorem total_bound {f g : Family s} (hf : Continuous f) (hg : Continuous g)
    {H : ℝ} (hH : 0 ≤ H) (hG : ∀ U, Active s.reference.beta U s.mass → ‖col (g U)‖ ≤ H) :
    total s f g ≤ H * Real.sqrt (budget s f / s.mass) := by
  have hp := residual_mass_pos s hs
  apply le_of_sq_le_sq _ (mul_nonneg hH (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (div_nonneg (budget_nonneg hs f) hp.le),← mul_div_assoc,
    le_div_iff₀' hp,mul_comm (H^2)]
  exact (total_sq hs hf hg).trans
    (mul_le_mul_of_nonneg_left (second_bound hs hg hG) (budget_nonneg hs f))

#print axioms XuGap.SeaRows.total
#print axioms XuGap.SeaRows.budget
#print axioms XuGap.SeaRows.second
#print axioms XuGap.SeaRows.total_sq
#print axioms XuGap.SeaRows.budget_nonneg
#print axioms XuGap.SeaRows.second_bound
#print axioms XuGap.SeaRows.total_bound

end XuGap.SeaRows
