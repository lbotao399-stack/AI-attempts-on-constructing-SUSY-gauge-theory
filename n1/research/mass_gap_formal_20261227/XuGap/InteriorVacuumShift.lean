import XuGap.BoostField
import XuGap.TimelikeOdd

/-!
# Strict spectral projections of physical translations and boosts
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    (u : ShortSeed 1) (hi : X.fields.parity i = true)

def JointSpectrum.isometricMove (S : JointSpectrum H) (x : Momentum) : H ≃ₗᵢ[ℂ] H where
  toFun := S.move x
  invFun := S.move (-x)
  map_add' := map_add (S.move x)
  map_smul' := map_smul (S.move x)
  left_inv v := by
    rw [← ContinuousLinearMap.mul_apply,← S.move_add,neg_add_cancel,S.move_zero]
    rfl
  right_inv v := by
    rw [← ContinuousLinearMap.mul_apply,← S.move_add,add_neg_cancel,S.move_zero]
    rfl
  norm_map' := S.unitary _

omit [CompleteSpace H] in
theorem JointSpectrum.full_regular (S : JointSpectrum H) (he : 0 ≤ E)
    (Y : H →L[ℂ] H) : RegularBand (fun x => S.fullShift E x Y) := by
  simp_rw [S.fullShift_apply he]
  convert S.moving_regular Y he 1 using 1
  funext x
  rw [JointSpectrum.moving,one_smul]

omit [CompleteSpace H] in
theorem JointSpectrum.interior_shift (S : JointSpectrum H) {Ω : H}
    (hΩ : S.cut 0 Ω = Ω) (he : 0 ≤ E) (x : Momentum) (Y : H →L[ℂ] H) :
    S.interiorCut E (S.fullShift E x Y Ω) = S.isometricMove x (S.interiorCut E (Y Ω)) := by
  rw [S.fullShift_apply he,S.transport_apply,ContinuousLinearMap.mul_apply,
    show S.move (-x) Ω = Ω from S.fixed_of_ground hΩ _,ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply,(S.interiorCut_move E x).eq,ContinuousLinearMap.mul_apply,
    compressed,ContinuousLinearMap.mul_apply,S.cut_ground hΩ he,
    ← ContinuousLinearMap.mul_apply (S.interiorCut E),← mul_assoc,S.interior_nested,
    ContinuousLinearMap.mul_apply]
  rfl

theorem ContinuumSector.BoostWeight.strict_band
    (h : X.action.Adapted g E R) (hw : X.BoostWeight g E j i k)
    (he : 0 < E) (hu : E ≤ 1) :
    (X.action.motion g).W (S.interiorCut E (originOp (X.fields.form i) E X.fields.vacuum)) =
      (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) • (S.spatialAt 1).P (boostedInterior E)
        (originOp (X.fields.form k) 1 X.fields.vacuum) := by
  rw [hw.band h he hu,ContinuousLinearMap.smul_apply,map_smul,map_smul,compressed,
    ContinuousLinearMap.mul_apply,S.cut_ground X.ground he.le,
    ← ContinuousLinearMap.mul_apply,← mul_assoc,S.interior_nested,ContinuousLinearMap.mul_apply,
    X.action.pull_apply,X.fixed,← h.project he,LinearIsometryEquiv.apply_symm_apply]

#print axioms XuGap.JointSpectrum.full_regular
#print axioms XuGap.JointSpectrum.interior_shift
#print axioms XuGap.ContinuumSector.BoostWeight.strict_band

end XuGap
