import XuGap.BoostEnergy
import XuGap.OddSlice

/-!
# Conjugating the unit band into the initial energy interval
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E : ℝ}
variable (B : AdaptedBoost A E) (e : GapScale) (D : ℝ → H →L[ℂ] H)

def AdaptedBoost.leg : H →L[ℂ] H :=
  (A.motion B.g).W.toContinuousLinearEquiv.toContinuousLinearMap * S.cut (E*e)

theorem AdaptedBoost.leg_value (v : H) :
    B.leg e v = (A.motion B.g).W (S.cut (E*e) v) := rfl

theorem AdaptedBoost.leg_norm : ‖B.leg e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [B.leg_value,(A.motion B.g).W.norm_map,one_mul]
  exact (S.cut_band _).apply v

variable [CompleteSpace H]

def AdaptedBoost.down : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℂ _ (ContinuousLinearMap.adjoint (B.leg e)) (B.leg e)

theorem AdaptedBoost.down_value (X : H →L[ℂ] H) (u v : H) :
    ⟪u,B.down e X v⟫_ℂ = ⟪B.leg e u,X (B.leg e v)⟫_ℂ :=
  by
    change ⟪u,ContinuousLinearMap.adjoint (B.leg e) (X (B.leg e v))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]

theorem AdaptedBoost.down_norm : ‖B.down e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  rw [one_mul]
  change ‖ContinuousLinearMap.adjoint (B.leg e) * X * B.leg e‖ ≤ _
  apply block_norm _ _ _ _ (B.leg_norm e)
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact B.leg_norm e

omit [CompleteSpace H] in
theorem AdaptedBoost.intertwine (z : Momentum) (v : H) :
    S.move (A.position B.g z) (B.leg e v) = B.leg e (S.move z v) := by
  rw [B.leg_value,B.leg_value]
  change S.U _ _ = _
  rw [A.covariant]
  exact congrArg (A.motion B.g).W (DFunLike.congr_fun (S.U_cut _ _).eq v)

theorem AdaptedBoost.slide (z : Momentum) (X : H →L[ℂ] H) :
    B.down e (S.transport (A.position B.g z) X) = S.transport z (B.down e X) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [B.down_value,S.transport_apply,S.transport_apply]
  simp only [ContinuousLinearMap.mul_apply]
  rw [← neg_neg (A.position B.g z),← S.move_inner,← neg_neg z,← S.move_inner]
  simp only [neg_neg,← map_neg,B.intertwine,B.down_value]

omit [CompleteSpace H] in
theorem JointSpectrum.spatial_origin (S : JointSpectrum H) (y : Spatial) :
    S.spatialSlice e D y 0 = S.transport ((e:ℝ)⁻¹ • spaceVector y)
      (compressed (S.cut e) (D 1)) := by
  rw [JointSpectrum.spatialSlice,S.slice_as_move,S.slice_as_left,S.rescale_origin,
    Nat.cast_zero,add_zero,S.transport_apply,compressed]
  have h : scaledPosition e 0 (-y) = -((e:ℝ)⁻¹ • spaceVector y) := by
    rw [← smul_neg,← map_neg]
    rfl
  rw [h,show scaledPosition e 0 y = (e:ℝ)⁻¹ • spaceVector y from rfl]
  simp only [mul_assoc]

#print axioms XuGap.AdaptedBoost.leg_value
#print axioms XuGap.AdaptedBoost.leg_norm
#print axioms XuGap.AdaptedBoost.down_value
#print axioms XuGap.AdaptedBoost.down_norm
#print axioms XuGap.AdaptedBoost.intertwine
#print axioms XuGap.AdaptedBoost.slide
#print axioms XuGap.JointSpectrum.spatial_origin

end XuGap
