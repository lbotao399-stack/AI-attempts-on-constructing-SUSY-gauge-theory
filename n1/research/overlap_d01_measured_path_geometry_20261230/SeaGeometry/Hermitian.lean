import SeaRoots.Application

/-! Only the Hermitian part of the integrated word is needed. This identity retains the original field order and the sign of its physical reading. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

def balanced (s : ActualU1ResidualStage) (f w : Family s) : ℂ :=
  (mixed s f w + star (mixed s w f)) / 2

theorem swap (f w : Family s) : balanced s w f = star (balanced s f w) := by
  simp only [balanced,Complex.star_def,map_div₀,map_add,map_ofNat,starRingEnd_self_apply]
  rw [add_comm]

theorem flip_norm (f w : Family s) : ‖balanced s f w‖ = ‖balanced s w f‖ := by
  rw [swap f w,norm_star]

include hs in
theorem ordered (f w : Family s) :
    balanced s f w = -(physical s f w + star (physical s w f)) / 2 := by
  rw [original hs,original hs,star_neg,neg_add,neg_neg,neg_neg,balanced]

include hs in
theorem of_two_orders {f w : Family s} {C : ℝ}
    (h : ‖physical s f w‖ ≤ C) (k : ‖physical s w f‖ ≤ C) : ‖balanced s f w‖ ≤ C := by
  rw [ordered hs,norm_div,norm_neg,Complex.norm_ofNat]
  have hl := norm_add_le (physical s f w) (star (physical s w f))
  rw [norm_star] at hl
  linarith

include hs in
theorem diagonal {f : Family s} (hf : Continuous f) : (balanced s f f).re = budget s f := by
  rw [balanced,← mixed_diag hs hf,Complex.star_def]
  simp [Complex.div_re]

#print axioms XuGap.SeaGeometry.balanced
#print axioms XuGap.SeaGeometry.swap
#print axioms XuGap.SeaGeometry.flip_norm
#print axioms XuGap.SeaGeometry.ordered
#print axioms XuGap.SeaGeometry.of_two_orders
#print axioms XuGap.SeaGeometry.diagonal

end XuGap.SeaGeometry
