import XuGap.ActualShiftCoreAlgebra
import XuGap.ActualContinuumEvenProductFar
import XuGap.ActualCenteredProductConstantBounds
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
omit [CompleteSpace H] in
theorem actualMoveCore_zero : T.moveCore 0=1 := by
  apply LinearMap.ext
  intro v
  exact Subtype.ext (congrArg (fun A:H→L[ℂ] H=>A v) T.move_zero)
omit [CompleteSpace H] in
theorem actualShiftCore_centeredProduct (x : Momentum) (F G : Module.End ℂ T.resolution.smooth) (c : ℂ) :
    T.shiftCore x (F*G-c • 1)=T.shiftCore x F*T.shiftCore x G-c • 1 := by
  unfold JointSpectrum.shiftCore
  have h1 : T.moveCore (-x)*T.moveCore x=1 := by rw [← actualMoveCore_add,neg_add_cancel,actualMoveCore_zero]
  have h2 : T.moveCore x*T.moveCore (-x)=1 := by rw [← actualMoveCore_add,add_neg_cancel,actualMoveCore_zero]
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,mul_assoc,h2]
  rw [← mul_assoc (T.moveCore (-x)) (T.moveCore x),h1,one_mul]

variable {ι L : Type*} [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)
variable (i : ι) (f g : SpaceTest)
def actualCenteredOriginalProduct : Module.End ℂ S.resolution.smooth :=
  (X.fields.smear i f).act*(X.fields.smear (X.fields.conjugate i) g).act -
    ⟪(X.fields.vacuum:H),((X.fields.smear i f).act*((X.fields.smear (X.fields.conjugate i) g).act)) X.fields.vacuum⟫_ℂ • 1

theorem actualCenteredOriginalProduct_cov (x : Momentum) :
    (S.shiftCore x (actualCenteredOriginalProduct X i f g) X.fields.vacuum:H)=
      S.move x (actualCenteredOriginalProduct X i f g X.fields.vacuum) := by
  have hfix : S.translate (-x) X.fields.vacuum=X.fields.vacuum := Subtype.ext (S.fixed_of_ground X.ground (splitPosition (-x)))
  change S.move x (actualCenteredOriginalProduct X i f g (S.translate (-x) X.fields.vacuum))=_
  rw [hfix]

theorem actualCenteredOriginalProduct_mean :
    ⟪(X.fields.vacuum:H),(actualCenteredOriginalProduct X i f g X.fields.vacuum:H)⟫_ℂ=0 := by
  unfold actualCenteredOriginalProduct
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Submodule.coe_sub,Submodule.coe_smul,
    Module.End.one_apply,inner_sub_right,inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K,X.fields.normalized]
  simp

theorem actualCenteredOriginalProduct_constant
    (hf : HasCompactSupport (⇑f:Momentum→ℂ)) (hg : HasCompactSupport (⇑g:Momentum→ℂ))
    (r : ℝ) (hfR : tsupport f ⊆ Metric.closedBall 0 r) (hgR : tsupport g ⊆ Metric.closedBall 0 r)
    (f₀ : 𝓢(Momentum,ℂ)) (τ : ℝ) (u v : S.resolution.smooth) (p : ℕ) (C : ℝ)
    (hCont : ∀ u v:S.resolution.smooth,Continuous (fun x=>⟪(u:H),(S.shiftCore x (actualCenteredOriginalProduct X i f g) v:H)⟫_ℂ))
    (hBound : ∀ x (u v:S.resolution.smooth), ‖⟪(u:H),(S.shiftCore x (actualCenteredOriginalProduct X i f g) v:H)⟫_ℂ‖≤
      C*S.resolution.pieces.p p u*S.resolution.pieces.p p v) :
    ExcludesConstant (spaceSmear f₀ (fun x=>⟪(u:H),(S.shiftCore x (actualCenteredOriginalProduct X i f g) v:H)⟫_ℂ) τ) := by
  let B := actualCenteredOriginalProduct X i f g
  have hCov (x:Momentum) : (S.shiftCore x B X.fields.vacuum:H)=S.move x (S.shiftCore 0 B X.fields.vacuum) := by
    rw [actualCenteredOriginalProduct_cov X i f g x,actualCenteredOriginalProduct_cov X i f g 0,S.move_zero,ContinuousLinearMap.one_apply]
  have hCenter : ⟪(X.fields.vacuum:H),(S.shiftCore 0 B X.fields.vacuum:H)⟫_ℂ=0 := by
    rw [actualCenteredOriginalProduct_cov X i f g 0,S.move_zero,ContinuousLinearMap.one_apply]
    exact actualCenteredOriginalProduct_mean X i f g
  have hFar (a : X.fields.fields univ) (K : Set Momentum) (hK : IsCompact K) :
      ∀ᶠ n:ℕ in atTop,∀ x∈K,Commute (S.shiftCore (spaceRay n+x) B) a.val.act := by
    unfold B actualCenteredOriginalProduct
    simp_rw [actualShiftCore_centeredProduct]
    exact actualContinuumEvenProduct_far X i f g hf hg r hfR hgR _ a K hK
  exact actualCenteredProduct_constant_bound X (fun x=>S.shiftCore x B) hCov hCenter hFar f₀ τ u v p C hCont hBound

#print axioms XuGap.actualMoveCore_zero
#print axioms XuGap.actualShiftCore_centeredProduct
#print axioms XuGap.actualCenteredOriginalProduct_cov
#print axioms XuGap.actualCenteredOriginalProduct_mean
#print axioms XuGap.actualCenteredOriginalProduct_constant
end XuGap