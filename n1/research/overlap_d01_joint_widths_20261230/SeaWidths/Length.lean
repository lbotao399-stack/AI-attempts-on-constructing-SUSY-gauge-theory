import SeaWidths.Cross

/-! Cauchy and the triangle inequality for the square root of the integrated price. Field dependence of the rows is unrestricted apart from continuity. -/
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

def length (s : ActualU1ResidualStage) (f : Family s) : ℝ := Real.sqrt (budget s f)

theorem positive (s : ActualU1ResidualStage) (f : Family s) : 0 ≤ length s f :=
  Real.sqrt_nonneg _

include hs in
theorem length_sq (f : Family s) : length s f ^ 2 = budget s f :=
  Real.sq_sqrt (budget_nonneg hs f)

include hs in
theorem length_scale (z : ℂ) (hf : Continuous f) :
    length s (z • f) = ‖z‖ * length s f := by
  rw [length,price_scale hs z hf,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

include hs in
theorem schwarz (hf : Continuous f) (hw : Continuous w) :
    ‖balanced s f w‖ ≤ length s f * length s w := by
  let b := balanced s f w
  by_cases h : b = 0
  · change ‖b‖ ≤ _
    rw [h,norm_zero]
    exact mul_nonneg (positive _ _) (positive _ _)
  have hq : |(balanced s ((star b) • f) w).re| ≤
      length s ((star b) • f) * length s w := real_bound hs (scale_cont _ hf) hw
  rw [scalar_left,length_scale hs _ hf,norm_star,Complex.star_def] at hq
  change |(conj b * b).re| ≤ ‖b‖ * length s f * length s w at hq
  rw [mul_comm (conj b),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_re,abs_of_nonneg (sq_nonneg _),pow_two,mul_assoc] at hq
  exact le_of_mul_le_mul_left hq (norm_pos_iff.mpr h)

include hs in
theorem triangle (hf : Continuous f) (hw : Continuous w) :
    length s (f+w) ≤ length s f + length s w := by
  apply le_of_sq_le_sq _ (add_nonneg (positive _ _) (positive _ _))
  rw [length_sq hs,budget_add hs hf hw,add_sq,length_sq hs,length_sq hs]
  have h : (balanced s f w).re ≤ length s f * length s w :=
    (le_abs_self _).trans (real_bound hs hf hw)
  linarith

#print axioms XuGap.SeaWidths.length
#print axioms XuGap.SeaWidths.positive
#print axioms XuGap.SeaWidths.length_sq
#print axioms XuGap.SeaWidths.length_scale
#print axioms XuGap.SeaWidths.schwarz
#print axioms XuGap.SeaWidths.triangle

end XuGap.SeaWidths
