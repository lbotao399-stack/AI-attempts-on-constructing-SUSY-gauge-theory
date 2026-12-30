import SeaWidths.Rate

/-! Identification by the ordered physical partner. The first bound is a real part of the original integral. The chiral version uses the physical spin mate. -/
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
theorem actual (hf : Controlled s f A) : -(physical s f f).re = budget s f := by
  rw [original hs,Complex.neg_re,neg_neg,controlled_diag hs hf]

include hs in
theorem chiral_second (hf : Controlled s f A) (hw : Controlled s w B)
    {σ : ℝ} (hc : Chiral s f σ) :
    s.mass * readTV s f w ^ 2 ≤ (-(σ:ℂ) * orderedPair s f).re * second s w := by
  rw [read_price hs hc,Complex.ofReal_re]
  exact two_slots hs hf hw

include hs in
theorem signed_second (hf : Controlled s f A) (hw : Controlled s w B) :
    s.mass * readTV s f w ^ 2 ≤ -(physical s f f).re * second s w := by
  rw [actual hs hf]
  exact two_slots hs hf hw

def watched (s : ActualU1ResidualStage) (f w : Family s) (θ : Field s → ℝ) : ℝ :=
  (∫ U, θ U * densityTV s f w U ∂links s) / s.Z.re

include hs in
theorem event_integral (hf : Controlled s f A) (hw : Controlled s w B)
    {θ : Field s → ℝ} (hθ : Measurable θ) {M : ℝ}
    (hm : ∀ U, Active s.reference.beta U s.mass → |θ U| ≤ M) :
    Integrable (fun U => θ U * densityTV s f w U) (links s) ∧
    |watched s f w θ| ≤ M * readTV s f w := by
  have hd := density_integrable hs hf hw
  have hb (U : Field s) : ‖θ U * densityTV s f w U‖ ≤ M * densityTV s f w U := by
    rw [density_eq hs,Real.norm_eq_abs,abs_mul]
    by_cases he : sea s U = 0
    · simp [he]
    rw [abs_of_nonneg (mul_nonneg (sea_nonneg s hs U) (variation_nonneg _ _ _ _))]
    exact mul_le_mul_of_nonneg_right (hm U (sea_active s hs he))
      (mul_nonneg (sea_nonneg s hs U) (variation_nonneg _ _ _ _))
  constructor
  · exact (hd.const_mul M).mono' (hθ.aestronglyMeasurable.mul hd.aestronglyMeasurable)
      (Eventually.of_forall hb)
  · rw [watched,readTV,abs_div,abs_of_pos (stage_positive s hs),← mul_div_assoc,
      ← integral_const_mul,← Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right
      (norm_integral_le_of_norm_le (hd.const_mul M) (Eventually.of_forall hb))
      (stage_positive s hs).le

#print axioms XuGap.SeaWidths.actual
#print axioms XuGap.SeaWidths.chiral_second
#print axioms XuGap.SeaWidths.signed_second
#print axioms XuGap.SeaWidths.watched
#print axioms XuGap.SeaWidths.event_integral

end XuGap.SeaWidths
