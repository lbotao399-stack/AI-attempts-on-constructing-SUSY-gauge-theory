import XuGap.ActualGeneralOddPair
import XuGap.ActualTransverseCrop
import XuGap.ActualShiftedSmoothCore
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (A B:Module.End ℂ S.resolution.smooth)
 (hAdj:∀ u v:S.resolution.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ)
def actualSpatialOdd (S:JointSpectrum H) (A:Module.End ℂ S.resolution.smooth) (x:Spatial):=
  S.shiftCore (spaceVector x) A
def actualSpatialPair (x y:Spatial):=
  actualSpatialOdd S B x * actualSpatialOdd S A y+actualSpatialOdd S A y * actualSpatialOdd S B x

theorem actualSpatialOdd_vacuum_norm (x:Spatial):
    ‖actualSpatialOdd S A x X.fields.vacuum‖=‖A X.fields.vacuum‖:=by
  have hfix:S.translate (-(spaceVector x)) X.fields.vacuum=X.fields.vacuum:=Subtype.ext
    (S.fixed_of_ground X.ground (splitPosition (-(spaceVector x))) )
  change ‖S.translate (spaceVector x) (A (S.translate (-(spaceVector x)) X.fields.vacuum))‖=_
  rw [hfix,S.translate_norm]

include hAdj in
theorem actualSpatialPair_vacuum (x y:Spatial):
    ‖⟪(X.fields.vacuum:H),(actualSpatialPair (S:=S) A B x y X.fields.vacuum:H)⟫_ℂ‖≤
      ‖A X.fields.vacuum‖^2+‖B X.fields.vacuum‖^2:=by
  let Ω:=X.fields.vacuum
  have h (x:Spatial) (u v:S.resolution.smooth):⟪(actualSpatialOdd S A x u:H),(v:H)⟫_ℂ=
    ⟪(u:H),(actualSpatialOdd S B x v:H)⟫_ℂ:=actualShiftCore_formal S A B hAdj (spaceVector x) u v
  have hBA (x:Spatial) (u v:S.resolution.smooth):⟪(actualSpatialOdd S B x u:H),(v:H)⟫_ℂ=
    ⟪(u:H),(actualSpatialOdd S A x v:H)⟫_ℂ:=by rw [←inner_conj_symm,←h,inner_conj_symm]
  unfold actualSpatialPair
  simp only [LinearMap.add_apply,Module.End.mul_apply,Submodule.coe_add,inner_add_right]
  rw [←h x Ω (actualSpatialOdd S A y Ω),←hBA y Ω (actualSpatialOdd S B x Ω)]
  refine (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)) |>.trans_eq ?_
  dsimp only [Ω]
  simp only [Submodule.norm_coe,actualSpatialOdd_vacuum_norm X]
  ring_nf

variable {E:ℝ} (he:0<E) (a b c d:ℝ)
def actualCropCore (S:JointSpectrum H) : H→ₗ[ℂ] S.resolution.smooth:=
  (originalSmoothCut S E).comp (S.read (actualTransverseCropSymbol E he.le a b c d)).toLinearMap

omit [CompleteSpace H] in
theorem actualCropCore_value (v:H):
    (actualCropCore he a b c d S v:H)=S.read (actualTransverseCropSymbol E he.le a b c d) v:=by
  change (S.cut E*S.read (actualTransverseCropSymbol E he.le a b c d)) v=_
  rw [actualTransverseCrop_inside]
omit [CompleteSpace H] in
theorem actualCropCore_contract (v:H):‖actualCropCore he a b c d S v‖≤‖v‖:=by
  change ‖(actualCropCore he a b c d S v:H)‖≤_
  rw [actualCropCore_value]
  simpa using (S.read (actualTransverseCropSymbol E he.le a b c d)).le_of_opNorm_le
    (actualTransverseCrop_contract S E he.le a b c d) v
omit [CompleteSpace H] in
theorem actualCropCore_fixed (v:H):S.cut E (actualCropCore he a b c d S v)=(actualCropCore he a b c d S v:H):=by
  rw [actualCropCore_value,←ContinuousLinearMap.mul_apply,actualTransverseCrop_inside]

include hAdj in
theorem actualSpatialPair_crop_refined (Y:Spatial→Spatial→H→L[ℂ] H)
    (hY:∀ x y (v:H),Y x y v=S.cut E (actualSpatialPair (S:=S) A B x y (originalSmoothCut S E v)))
    {ε:ℝ} (_hε:0≤ε)
    (hcenter:∀ x y,
      ‖S.read (actualTransverseCropSymbol E he.le a b c d)*
        (Y x y-⟪(X.fields.vacuum:H),(actualSpatialPair (S:=S) A B x y X.fields.vacuum:H)⟫_ℂ • S.cut E)*
        S.read (actualTransverseCropSymbol E he.le a b c d)‖≤ε)
    (x y:Spatial) (v:H):
    ‖⟪(actualCropCore he a b c d S v:H),(actualSpatialPair (S:=S) A B x y (actualCropCore he a b c d S v):H)⟫_ℂ‖≤
      (‖A X.fields.vacuum‖^2+‖B X.fields.vacuum‖^2+ε)*‖v‖^2:=by
  let P:=S.read (actualTransverseCropSymbol E he.le a b c d)
  let u:=actualCropCore he a b c d S v
  let ω:=⟪(X.fields.vacuum:H),(actualSpatialPair (S:=S) A B x y X.fields.vacuum:H)⟫_ℂ
  have hu:(u:H)=P v:=actualCropCore_value (S:=S) he a b c d v
  have hfix:S.cut E u=(u:H):=actualCropCore_fixed (S:=S) he a b c d v
  have hnorm:‖P‖≤1:=actualTransverseCrop_contract S E he.le a b c d
  have Pnorm:‖P*(S.cut E)*P‖≤1:=by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_one₀ ?_ (norm_nonneg _) hnorm
    exact (norm_mul_le _ _).trans (mul_le_one₀ hnorm (norm_nonneg _) (S.cut_band E).contraction)
  have hω:‖ω‖≤‖A X.fields.vacuum‖^2+‖B X.fields.vacuum‖^2:=actualSpatialPair_vacuum X A B hAdj x y
  have hbound:‖P*Y x y*P‖≤‖A X.fields.vacuum‖^2+‖B X.fields.vacuum‖^2+ε:=by
    have heq:P*Y x y*P=P*(Y x y-ω • S.cut E)*P+ω • (P*S.cut E*P):=by
      rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc]
      abel
    rw [heq]
    have h0:‖P*(Y x y-ω • S.cut E)*P‖≤ε:=hcenter x y
    have h1:‖ω • (P*S.cut E*P)‖≤‖ω‖:=by
      exact (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) Pnorm)
    linarith [(norm_add_le (P*(Y x y-ω • S.cut E)*P) (ω • (P*S.cut E*P))).trans
      (add_le_add h0 (h1.trans hω))]
  have heq:⟪(u:H),(actualSpatialPair (S:=S) A B x y u:H)⟫_ℂ=⟪v,(P*Y x y*P) v⟫_ℂ:=by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,←actualTransverseCrop_hermitian S E he.le a b c d]
    change ⟪(u:H),(actualSpatialPair (S:=S) A B x y u:H)⟫_ℂ=⟪P v,Y x y (P v)⟫_ℂ
    rw [←hu,hY]
    have hh:originalSmoothCut S E u=u:=Subtype.ext hfix
    rw [hh,←(S.cut_band E).hermitian,hfix]
  change ‖⟪(u:H),(actualSpatialPair (S:=S) A B x y u:H)⟫_ℂ‖≤_
  rw [heq,pow_two]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((P*Y x y*P).le_of_opNorm_le hbound v) (norm_nonneg _)).trans_eq ?_
  ring_nf

#print axioms XuGap.actualSpatialOdd_vacuum_norm
#print axioms XuGap.actualSpatialPair_vacuum
#print axioms XuGap.actualCropCore_value
#print axioms XuGap.actualCropCore_contract
#print axioms XuGap.actualCropCore_fixed
#print axioms XuGap.actualSpatialPair_crop_refined
end XuGap
