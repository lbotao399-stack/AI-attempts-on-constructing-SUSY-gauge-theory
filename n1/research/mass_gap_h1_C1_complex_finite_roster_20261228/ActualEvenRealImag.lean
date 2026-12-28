import XuGap.ActualPairCenterSplit
noncomputable section
open MeasureTheory Real Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap ComplexConjugate
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (B G:Module.End ℂ S.resolution.smooth)
def actualEvenReal:= (1/2:ℂ) • (B+G)
def actualEvenImag:= (-Complex.I/2:ℂ) • (B-G)
variable (hAdj:∀ u v:S.resolution.smooth,⟪(B u:H),(v:H)⟫_ℂ=⟪(u:H),(G v:H)⟫_ℂ)
omit [CompleteSpace H] in
include hAdj in
theorem actualEvenReal_symm:(actualEvenReal (S:=S) B G).IsSymmetric:=by
  have hBA (u v:S.resolution.smooth):⟪(G u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ:=by rw [←inner_conj_symm,←hAdj,inner_conj_symm]
  intro u v
  change ⟪(actualEvenReal (S:=S) B G u:H),(v:H)⟫_ℂ=⟪(u:H),(actualEvenReal (S:=S) B G v:H)⟫_ℂ
  unfold actualEvenReal
  simp only [LinearMap.smul_apply,LinearMap.add_apply,Submodule.coe_smul_of_tower,Submodule.coe_add,inner_smul_left,
    inner_smul_right,inner_add_left,inner_add_right]
  rw [hAdj,hBA,show (starRingEnd ℂ) (1/2:ℂ)=1/2 by rw [map_div₀,map_one,map_ofNat]]
  ring
omit [CompleteSpace H] in
include hAdj in
theorem actualEvenImag_symm:(actualEvenImag (S:=S) B G).IsSymmetric:=by
  have hBA (u v:S.resolution.smooth):⟪(G u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ:=by rw [←inner_conj_symm,←hAdj,inner_conj_symm]
  intro u v
  change ⟪(actualEvenImag (S:=S) B G u:H),(v:H)⟫_ℂ=⟪(u:H),(actualEvenImag (S:=S) B G v:H)⟫_ℂ
  unfold actualEvenImag
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,Submodule.coe_smul_of_tower,Submodule.coe_sub,inner_smul_left,
    inner_smul_right,inner_sub_left,inner_sub_right]
  rw [hAdj,hBA,show (starRingEnd ℂ) (-Complex.I/2:ℂ)=Complex.I/2 by rw [map_div₀,map_neg,Complex.conj_I,neg_neg,map_ofNat]]
  ring
omit [CompleteSpace H] in
theorem actualEven_realImag:B=actualEvenReal (S:=S) B G+Complex.I • actualEvenImag (S:=S) B G:=by
  unfold actualEvenReal actualEvenImag
  rw [smul_smul,show Complex.I*(-Complex.I/2)=1/2 by rw [←mul_div_assoc,mul_neg,Complex.I_mul_I];ring]
  rw [smul_add,smul_sub]
  calc
    _ = (1/2+1/2:ℂ) • B:=by rw [show (1/2+1/2:ℂ)=1 by norm_num,one_smul]
    _ = _ :=by rw [add_smul];abel
theorem actualEven_centerRealImag:actualCenteredCore X B=actualCenteredCore X (actualEvenReal (S:=S) B G)+
    Complex.I • actualCenteredCore X (actualEvenImag (S:=S) B G):=by
  conv_lhs => rw [actualEven_realImag B G,actualCenteredCore_add,actualCenteredCore_smul]
#print axioms XuGap.actualEvenReal_symm
#print axioms XuGap.actualEvenImag_symm
#print axioms XuGap.actualEven_realImag
#print axioms XuGap.actualEven_centerRealImag
end XuGap
