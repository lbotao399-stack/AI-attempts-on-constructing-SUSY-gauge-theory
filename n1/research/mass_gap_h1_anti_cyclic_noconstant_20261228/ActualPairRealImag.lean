import XuGap.ActualPairShift
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (A B:Module.End ℂ S.resolution.smooth)
 (hAdj:∀ u v:S.resolution.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ)
def actualSpatialPairStar (x y:Spatial):=actualSpatialPair (S:=S) A B y x
omit [CompleteSpace H] in
include hAdj in
theorem actualSpatialPair_formal (x y:Spatial) (u v:S.resolution.smooth):
    ⟪(actualSpatialPair (S:=S) A B x y u:H),(v:H)⟫_ℂ=
      ⟪(u:H),(actualSpatialPairStar (S:=S) A B x y v:H)⟫_ℂ:=by
  have h (z:Spatial) (u v:S.resolution.smooth):⟪(actualSpatialOdd S A z u:H),(v:H)⟫_ℂ=
    ⟪(u:H),(actualSpatialOdd S B z v:H)⟫_ℂ:=actualShiftCore_formal S A B hAdj (spaceVector z) u v
  have hBA (z:Spatial) (u v:S.resolution.smooth):⟪(actualSpatialOdd S B z u:H),(v:H)⟫_ℂ=
    ⟪(u:H),(actualSpatialOdd S A z v:H)⟫_ℂ:=by rw [←inner_conj_symm,←h,inner_conj_symm]
  unfold actualSpatialPairStar actualSpatialPair
  simp only [LinearMap.add_apply,Module.End.mul_apply,Submodule.coe_add,inner_add_left,inner_add_right]
  rw [hBA x,h y,h y,hBA x]

def actualPairReal (d:Spatial):=
  (1/2:ℂ) • (actualSpatialPair (S:=S) A B 0 d+actualSpatialPairStar (S:=S) A B 0 d)
def actualPairImag (d:Spatial):=
  (-Complex.I/2:ℂ) • (actualSpatialPair (S:=S) A B 0 d-actualSpatialPairStar (S:=S) A B 0 d)

omit [CompleteSpace H] in
include hAdj in
theorem actualPairReal_symmetric (d:Spatial):(actualPairReal (S:=S) A B d).IsSymmetric:=by
  intro u v
  change ⟪(actualPairReal (S:=S) A B d u:H),(v:H)⟫_ℂ=⟪(u:H),(actualPairReal (S:=S) A B d v:H)⟫_ℂ
  unfold actualPairReal
  simp only [LinearMap.smul_apply,LinearMap.add_apply,Submodule.coe_smul_of_tower,Submodule.coe_add,
    inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,map_div,map_one,Complex.conj_ofNat]
  rw [actualSpatialPair_formal A B hAdj 0 d,actualSpatialPairStar,actualSpatialPair_formal A B hAdj d 0,actualSpatialPairStar]
  rw [show (starRingEnd ℂ) (1/2:ℂ)=1/2 by rw [map_div₀,map_one,map_ofNat]]
  ring
omit [CompleteSpace H] in
include hAdj in
theorem actualPairImag_symmetric (d:Spatial):(actualPairImag (S:=S) A B d).IsSymmetric:=by
  intro u v
  change ⟪(actualPairImag (S:=S) A B d u:H),(v:H)⟫_ℂ=⟪(u:H),(actualPairImag (S:=S) A B d v:H)⟫_ℂ
  unfold actualPairImag
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,Submodule.coe_smul_of_tower,Submodule.coe_sub,
    inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,map_div,map_neg,Complex.conj_I,Complex.conj_ofNat,neg_neg]
  rw [actualSpatialPair_formal A B hAdj 0 d,actualSpatialPairStar,actualSpatialPair_formal A B hAdj d 0,actualSpatialPairStar]
  rw [show (starRingEnd ℂ) (-Complex.I/2:ℂ)=Complex.I/2 by rw [map_div₀,map_neg,Complex.conj_I,neg_neg,map_ofNat]]
  ring

omit [CompleteSpace H] in
theorem actualPair_real_imag (d:Spatial):
    actualSpatialPair (S:=S) A B 0 d=actualPairReal (S:=S) A B d+Complex.I • actualPairImag (S:=S) A B d:=by
  unfold actualPairReal actualPairImag
  rw [smul_smul,show Complex.I*(-Complex.I/2)=1/2 by rw [←mul_div_assoc,mul_neg,Complex.I_mul_I];ring]
  rw [smul_add,smul_sub]
  calc
    _ = (1/2+1/2:ℂ) • actualSpatialPair (S:=S) A B 0 d:=by rw [show (1/2+1/2:ℂ)=1 by norm_num,one_smul]
    _ = _ :=by rw [add_smul];abel

def actualCenteredCore (D:Module.End ℂ S.resolution.smooth):=
  D-⟪(X.fields.vacuum:H),(D X.fields.vacuum:H)⟫_ℂ • 1
theorem actualCenteredCore_vacuum (D:Module.End ℂ S.resolution.smooth):
    ⟪(X.fields.vacuum:H),(actualCenteredCore X D X.fields.vacuum:H)⟫_ℂ=0:=by
  unfold actualCenteredCore
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_sub,Submodule.coe_smul_of_tower,inner_sub_right,inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K,show ‖(X.fields.vacuum:H)‖=1 from X.fields.normalized]
  simp

#print axioms XuGap.actualSpatialPair_formal
#print axioms XuGap.actualPairReal_symmetric
#print axioms XuGap.actualPairImag_symmetric
#print axioms XuGap.actualPair_real_imag
#print axioms XuGap.actualCenteredCore_vacuum
end XuGap
