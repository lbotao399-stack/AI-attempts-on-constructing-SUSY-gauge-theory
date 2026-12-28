import XuGap.CoreSymmetry
import XuGap.PhysicalSmear
import XuGap.MomentumAction

/-!
# Rotation of compact smears on the smooth domain

A rotation has unit Jacobian. Its field mixing coefficients act on
the full compact test before projecting to the indicated parity.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


def LorentzAction.symmetry (A : LorentzAction S L) (a : L) :
    CoreSymmetry S.resolution.smooth where
  U := (A.motion a).W
  V := {
    toFun := A.transform a
    invFun := A.transform a⁻¹
    map_add' := fun x y => Subtype.ext (map_add (A.motion a).W _ _)
    map_smul' := fun c x => Subtype.ext (map_smul (A.motion a).W c _)
    left_inv := fun x => Subtype.ext (by
      change (A.motion a⁻¹).W ((A.motion a).W x) = _
      rw [← A.product,inv_mul_cancel,A.one])
    right_inv := fun x => Subtype.ext (A.motion_inverse a _)
  }
  agree _ := rfl

theorem rotated_test (R : Momentum ≃ₗᵢ[ℝ] Momentum) (f : SpaceTest)
    (hf : HasCompactSupport ⇑f) :
    ∃ u : SpaceTest, HasCompactSupport ⇑u ∧ tsupport u ⊆ R '' tsupport f ∧
      ∀ y, u (R y) = f y := by
  have hc := hf.image R.continuous
  have hs : tsupport (fun y => f (R.symm y)) ⊆ R '' tsupport f := by
    apply closure_minimal _ hc.isClosed
    exact fun y hy => ⟨R.symm y,subset_tsupport f hy,R.apply_symm_apply _⟩
  have hd : ContDiff ℝ ∞ (fun y => f (R.symm y)) :=
    f.smooth'.comp R.symm.toContinuousLinearEquiv.contDiff
  have ht : HasCompactSupport (fun y => f (R.symm y)) :=
    hc.of_isClosed_subset (isClosed_tsupport _) hs
  exact ⟨compactSchwartz hd ht,ht,hs,fun y => congrArg f (R.symm_apply_apply y)⟩

def ContinuumSector.mixedSmear (a : L) (i : ι) (u : SpaceTest) :
    Module.End ℂ S.resolution.smooth :=
  (X.mix a i).sum fun j c => c • (X.fields.smear j u).act

theorem ContinuumSector.mixed_value (a : L) (i : ι) (u : SpaceTest)
    (hu : HasCompactSupport ⇑u) (v w : S.resolution.smooth) :
    ⟪(v:H), (X.mixedSmear a i u w : H)⟫_ℂ =
    ∫ y, u y * (X.mix a i).sum (fun j c => c * (X.fields.form j).read y v w) := by
  simp only [mixedSmear,Finsupp.sum,LinearMap.sum_apply,Submodule.coe_sum,
    inner_sum,LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right,
    X.fields.sample _ _ hu]
  simp_rw [Finset.mul_sum,mul_left_comm (u _) (X.mix a i _)]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul]
  intro j _
  exact (X.sample_integrable j u hu v w).const_mul _

theorem ContinuumSector.mixed_rotation (a : L) (R : Momentum ≃ₗᵢ[ℝ] Momentum)
    (hr : ∀ x, R x = X.action.position a x) (i : ι) (f u : SpaceTest)
    (hf : HasCompactSupport ⇑f) (hu : HasCompactSupport ⇑u) (he : ∀ y, u (R y) = f y) :
    (X.action.symmetry a).V.conj (X.fields.smear i f).act = X.mixedSmear a i u := by
  let T := X.action.symmetry a
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_right (𝕜 := ℂ)
  intro w
  obtain ⟨z,rfl⟩ := T.V.surjective w
  obtain ⟨b,rfl⟩ := T.V.surjective v
  rw [inner_sub_right,sub_eq_zero,LinearEquiv.conj_apply_apply,T.V.symm_apply_apply,
    X.mixed_value a i u hu,T.agree,T.agree,T.U.inner_map_map,X.fields.sample i f hf,
    ← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (fun y => u y * (X.mix a i).sum (fun j c =>
        c * (X.fields.form j).read y (T.V z) (T.V b)))]
  apply integral_congr_ae
  filter_upwards with x
  rw [he,hr,X.transform a i x]
  rfl

#print axioms XuGap.rotated_test
#print axioms XuGap.ContinuumSector.mixed_value
#print axioms XuGap.ContinuumSector.mixed_rotation

end XuGap
