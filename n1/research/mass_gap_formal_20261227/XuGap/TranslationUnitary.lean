import XuGap.TimelikePush

/-!
# Projected translates on the vacuum are genuine unitary orbits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)


def JointSpectrum.motionEquiv (x : Momentum) : H ≃ₗᵢ[ℂ] H where
  toFun := S.move x
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := S.move (-x)
  left_inv := S.inverse_move x
  right_inv v := by simpa using S.inverse_move (-x) v
  norm_map' := S.unitary _

theorem JointSpectrum.projected_motion {Ω : H} (ho : S.cut 0 Ω = Ω)
    (e : GapScale) (D : ℝ → H →L[ℂ] H) (E : ℝ) (x : Momentum) :
    S.interior (E*e) (sliceTranslate S e D E x Ω) =
    S.motionEquiv ((e:ℝ)⁻¹ • x) (S.interior (E*e) (sliceTranslate S e D E 0 Ω)) := by
  let y := (e:ℝ)⁻¹ • x
  have hc : Commute (S.interior (E*e)) (S.move y) :=
    S.borel_commute (setSymbol_bounded (timelikeCut_measurable _)) (translationWave_bounded _)
  have hf : S.move (-y) Ω = Ω := S.fixed_of_ground ho _
  rw [sliceTranslate,JointSpectrum.moving,JointSpectrum.moving,smul_zero,
    S.transport_zero,S.transport_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    hf,← ContinuousLinearMap.mul_apply,hc.eq]
  rfl

theorem JointSpectrum.spatial_rescale (e : GapScale) (y : Spatial) :
    (S.rescale e).spatialSpec.U y = S.move ((e:ℝ)⁻¹ • spaceVector y) := by
  refine congrArg S.read ?_
  funext p
  exact (scaledPosition_phase e 0 y p).symm

#print axioms XuGap.JointSpectrum.projected_motion
#print axioms XuGap.JointSpectrum.spatial_rescale

end XuGap
