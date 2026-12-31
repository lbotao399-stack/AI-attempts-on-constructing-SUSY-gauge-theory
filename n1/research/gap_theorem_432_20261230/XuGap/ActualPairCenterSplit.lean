import XuGap.ActualPairRealImag
import XuGap.ActualPairShift

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace XuGap

variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)

theorem actualCenteredCore_add (D F:Module.End ℂ S.resolution.smooth):
    actualCenteredCore X (D+F)=actualCenteredCore X D+actualCenteredCore X F:=by
  unfold actualCenteredCore
  simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_right,add_smul]
  abel

theorem actualCenteredCore_smul (c:ℂ) (D:Module.End ℂ S.resolution.smooth):
    actualCenteredCore X (c • D)=c • actualCenteredCore X D:=by
  unfold actualCenteredCore
  simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right,smul_eq_mul,smul_sub,smul_smul]

theorem actualPair_centered_split (A B:Module.End ℂ S.resolution.smooth) (d:Spatial):
    actualCenteredCore X (actualSpatialPair (S:=S) A B 0 d)=
      actualCenteredCore X (actualPairReal (S:=S) A B d)+
      Complex.I • actualCenteredCore X (actualPairImag (S:=S) A B d):=by
  rw [actualPair_real_imag,actualCenteredCore_add,actualCenteredCore_smul]

theorem actualCenteredCore_symm (D:Module.End ℂ S.resolution.smooth) (h:D.IsSymmetric):
    (actualCenteredCore X D).IsSymmetric:=by
  let ω:=⟪(X.fields.vacuum:H),(D X.fields.vacuum:H)⟫_ℂ
  have hω:star ω=ω:=by
    change (starRingEnd ℂ) ⟪(X.fields.vacuum:H),(D X.fields.vacuum:H)⟫_ℂ=⟪(X.fields.vacuum:H),(D X.fields.vacuum:H)⟫_ℂ
    rw [inner_conj_symm]
    exact h _ _
  intro u v
  change ⟪(actualCenteredCore X D u:H),(v:H)⟫_ℂ=⟪(u:H),(actualCenteredCore X D v:H)⟫_ℂ
  unfold actualCenteredCore
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_sub,
    Submodule.coe_smul_of_tower,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right]
  change ⟪(D u:H),(v:H)⟫_ℂ-(star ω)*⟪(u:H),(v:H)⟫_ℂ=
    ⟪(u:H),(D v:H)⟫_ℂ-ω*⟪(u:H),(v:H)⟫_ℂ
  rw [hω]
  exact congrArg (fun z:ℂ=>z-ω*⟪(u:H),(v:H)⟫_ℂ) (h u v)

end XuGap
