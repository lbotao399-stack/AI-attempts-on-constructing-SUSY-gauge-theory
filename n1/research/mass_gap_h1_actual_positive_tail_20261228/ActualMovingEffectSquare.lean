import XuGap.ActualSpatialQuadratic
import XuGap.ActualFieldGraphEffect
import XuGap.PhysicalBand
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
theorem actualMoving_effect_square (Q : FieldGraph H) (t E r : ℝ) (_he : 0 ≤ E)
    (x : Momentum) (v : H) :
    ‖T.moving (Q.effect t) E r x v‖^2 ≤
      (actualSpatialMatrix T (Q.effect t) (T.cut E v) (splitPosition (r • x))).re := by
  rw [JointSpectrum.moving,T.transport_cut]
  change ‖T.cut E (T.transport (r • x) (Q.effect t) (T.cut E v))‖^2 ≤ _
  have hc : ‖T.cut E‖ ≤ 1 := T.cost (energySymbol_bounded E) 1 (fun p => by
    simp only [energySymbol]; split <;> simp)
  have hh := (T.cut E).le_of_opNorm_le hc (T.transport (r • x) (Q.effect t) (T.cut E v))
  rw [one_mul] at hh
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  rw [JointSpectrum.transport_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,JointSpectrum.move,T.unitary]
  exact Q.effect_square t _
#print axioms XuGap.actualMoving_effect_square
end XuGap
