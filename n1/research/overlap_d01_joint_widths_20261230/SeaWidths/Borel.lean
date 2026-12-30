import SeaWidths.Dominated

/-! Whole-height price and variation for two Borel rows, without regularity or a chirality assumption on the second row. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}

include hs in
theorem density_integrable (hf : Controlled s f A) (hw : Controlled s w B) :
    Integrable (densityTV s f w) (links s) := by
  rw [density_eq hs]
  exact tv_ok hs hf hw

include hs in
theorem two_slots (hf : Controlled s f A) (hw : Controlled s w B) :
    s.mass * readTV s f w ^ 2 ≤ budget s f * second s w := by
  rw [read_eq hs]
  unfold total budget second
  apply average_sq hs (tv_ok hs hf hw) (cost_ok hs hf) (second_ok hs hw)
  · exact fun _ h => power_nonneg h _
  · exact fun _ _ => sq_nonneg _
  exact fun _ h => price_sq h _ _

include hs in
theorem uniform_second (hw : Controlled s w B) : second s w ≤ B^2 := by
  apply (div_le_iff₀ (stage_positive s hs)).mpr
  rw [← sea_total,← integral_const_mul]
  apply integral_mono (second_ok hs hw) ((sea_integrable s).const_mul _)
  intro U
  by_cases he : sea s U = 0
  · simp [he]
  change sea s U * ‖col (w U)‖^2 ≤ B^2 * sea s U
  rw [mul_comm (B^2)]
  exact mul_le_mul_of_nonneg_left (control_square hw U (sea_active s hs he)) (sea_nonneg s hs _)

include hs in
theorem two_bound (hf : Controlled s f A) (hw : Controlled s w B)
    (hB : 0 ≤ B) {p : ℝ} (hp : budget s f ≤ p) :
    readTV s f w ≤ B * Real.sqrt (p / s.mass) := by
  have hm := residual_mass_pos s hs
  have hv := budget_nonneg hs f
  apply le_of_sq_le_sq _ (mul_nonneg hB (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (div_nonneg (hv.trans hp) hm.le),← mul_div_assoc,
    le_div_iff₀' hm,mul_comm (B^2)]
  exact (two_slots hs hf hw).trans ((mul_le_mul_of_nonneg_left
    (uniform_second hs hw) hv).trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _)))

#print axioms XuGap.SeaWidths.density_integrable
#print axioms XuGap.SeaWidths.two_slots
#print axioms XuGap.SeaWidths.uniform_second
#print axioms XuGap.SeaWidths.two_bound

end XuGap.SeaWidths
