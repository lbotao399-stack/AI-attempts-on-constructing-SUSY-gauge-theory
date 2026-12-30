import SeaRoots.Weight

/-! The normalized mixed price is the negative of an original ordered two-field read. No chiral or factorization assumption is used. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)


def mixed (s : ActualU1ResidualStage) (f w : Family s) :=
  (∫ U, weight s f w U ∂links s) / s.Z

def physical (s : ActualU1ResidualStage) (f w : Family s) :=
  s.read 2 (fun U => fields U (f U) (partnerRow (w U)))

include hs in
theorem original (f w : Family s) : physical s f w = -mixed s f w := by
  unfold physical ActualU1ResidualStage.read ActualU1ResidualStage.num numerator mixed links
  rw [← neg_div,← integral_neg]
  apply congrArg (· / s.Z)
  apply integral_congr_ae
  filter_upwards with U
  by_cases hu : gaugeDensity s.reference.beta U = 0
  · simp [weight,sea,hu]
  rw [weight,actual_sea,actual_center (stage_active s hs hu),as_line,mul_neg,mul_assoc]

include hs in
theorem mixed_diag {f : Family s} (hf : Continuous f) :
    (mixed s f f).re = budget s f := by
  have hz : (s.Z.re : ℂ) = s.Z := by
    exact Complex.ext rfl (by rw [Complex.ofReal_im,stage_real])
  unfold mixed budget bracket
  have hi : (∫ U, (weight s f f U).re ∂links s) = (∫ U, weight s f f U ∂links s).re :=
    integral_re (weight_ok hs hf hf)
  conv_lhs => rw [← hz,Complex.div_ofReal_re,← hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  rw [weight,Complex.re_ofReal_mul,price_pair]

#print axioms XuGap.SeaRoots.mixed
#print axioms XuGap.SeaRoots.physical
#print axioms XuGap.SeaRoots.original
#print axioms XuGap.SeaRoots.mixed_diag

end XuGap.SeaRoots
