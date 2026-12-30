import SeaWidths.Positive

/-! The Hermitian part controls the price of a sum, including different measured widths at a common root. -/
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

include hs in
theorem budget_add (hf : Continuous f) (hw : Continuous w) :
    budget s (f+w) = budget s f + 2*(balanced s f w).re + budget s w := by
  rw [← mixed_diag hs (show Continuous (f+w) from hf.add hw),← mixed_diag hs hf,← mixed_diag hs hw,
    mixed_add_left hs hf hw (show Continuous (f+w) from hf.add hw),mixed_add_right hs hf hf hw,
    mixed_add_right hs hw hf hw,balanced]
  simp [Complex.div_re]
  ring

theorem scalar_left (s : ActualU1ResidualStage) (f w : Family s) (z : ℂ) :
    balanced s (z • f) w = z * balanced s f w := by
  simpa only [one_smul,star_one,mul_one] using scaled_pair (s:=s) z 1 f w

include hs in
theorem pencil (hf : Continuous f) (hw : Continuous w) (t : ℝ) :
    budget s ((t:ℂ) • f + w) =
      t^2 * budget s f + 2*t*(balanced s f w).re + budget s w := by
  rw [budget_add hs (scale_cont _ hf) hw,price_scale hs _ hf,scalar_left,
    Complex.re_ofReal_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_assoc 2]

include hs in
theorem real_bound (hf : Continuous f) (hw : Continuous w) :
    |(balanced s f w).re| ≤ Real.sqrt (budget s f) * Real.sqrt (budget s w) := by
  apply bound_of_square (budget_nonneg hs f)
  apply discriminant (budget_nonneg hs f)
  intro t
  rw [← pencil hs hf hw t]
  exact budget_nonneg hs _

#print axioms XuGap.SeaWidths.budget_add
#print axioms XuGap.SeaWidths.scalar_left
#print axioms XuGap.SeaWidths.pencil
#print axioms XuGap.SeaWidths.real_bound

end XuGap.SeaWidths
