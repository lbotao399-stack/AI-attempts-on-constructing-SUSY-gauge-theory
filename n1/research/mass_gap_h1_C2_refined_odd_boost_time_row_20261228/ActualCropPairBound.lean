import XuGap.ActualPairCenterSplit
import XuGap.ActualCroppedCenteredSum
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (A B:Module.End ℂ S.resolution.smooth)
 (hAdj:∀ u v:S.resolution.smooth,⟪(A u:H),(v:H)⟫_ℂ=⟪(u:H),(B v:H)⟫_ℂ)
 {E:ℝ} (he:0<E)
 (a b c f:ℝ)
omit [CompleteSpace H] in
theorem actualCropCore_shift (x:Momentum) (v:H):
    S.translate x (actualCropCore he a b c f S v)=actualCropCore he a b c f S (S.move x v):=by
  apply Subtype.ext
  change S.move x (actualCropCore he a b c f S v)=(actualCropCore he a b c f S (S.move x v):H)
  rw [actualCropCore_value,actualCropCore_value,←ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply]
  exact DFunLike.congr_fun (actualSpectralRead_commMove S (actualTransverseCrop_bounded E he.le a b c f) x).symm.eq v
omit [CompleteSpace H] in
theorem actualCropCore_pair_difference (x y:Spatial) (v:H):
    ⟪(actualCropCore he a b c f S v:H),(actualSpatialPair (S:=S) A B x y (actualCropCore he a b c f S v):H)⟫_ℂ=
      ⟪(actualCropCore he a b c f S (S.move (-(spaceVector x)) v):H),
        (actualSpatialPair (S:=S) A B 0 (y-x) (actualCropCore he a b c f S (S.move (-(spaceVector x)) v)):H)⟫_ℂ:=by
  rw [actualSpatialPair_shift S]
  change ⟪(actualCropCore he a b c f S v:H),S.move (spaceVector x)
     (actualSpatialPair (S:=S) A B 0 (y-x) (S.translate (-(spaceVector x)) (actualCropCore he a b c f S v)):H)⟫_ℂ=_
  have h:=S.move_inner (-(spaceVector x)) (actualCropCore he a b c f S v:H)
    (actualSpatialPair (S:=S) A B 0 (y-x) (S.translate (-(spaceVector x)) (actualCropCore he a b c f S v)):H)
  rw [neg_neg] at h
  rw [←h,actualCropCore_shift he a b c f]
  have hu:=congrArg Subtype.val (actualCropCore_shift (S:=S) he a b c f (-(spaceVector x)) v)
  change S.move (-(spaceVector x)) (actualCropCore he a b c f S v:H)=(actualCropCore he a b c f S (S.move (-(spaceVector x)) v):H) at hu
  rw [hu]

theorem actualCropCore_centered_read (D:Module.End ℂ S.resolution.smooth) (Z:H→L[ℂ] H)
    (hZ:∀ v:H,Z v=S.cut E (D (X.energy.core he.le v):H))
    {K:ℝ} (hK:‖S.read (actualTransverseCropSymbol E he.le a b c f)*Z*
        S.read (actualTransverseCropSymbol E he.le a b c f)‖≤K) (v:H):
    ‖⟪(actualCropCore he a b c f S v:H),(D (actualCropCore he a b c f S v):H)⟫_ℂ‖≤K*‖v‖^2:=by
  let P:=S.read (actualTransverseCropSymbol E he.le a b c f)
  let u:=actualCropCore he a b c f S v
  have hu:(u:H)=P v:=actualCropCore_value he a b c f v
  have hfix:S.cut E u=(u:H):=actualCropCore_fixed he a b c f v
  have heq:⟪(u:H),(D u:H)⟫_ℂ=⟪v,(P*Z*P) v⟫_ℂ:=by
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,←actualTransverseCrop_hermitian S E he.le a b c f]
    change ⟪(u:H),(D u:H)⟫_ℂ=⟪P v,Z (P v)⟫_ℂ
    rw [←hu,hZ]
    have hh:X.energy.core he.le u=u:=Subtype.ext hfix
    rw [hh,←(S.cut_band E).hermitian,hfix]
  change ‖⟪(u:H),(D u:H)⟫_ℂ‖≤_
  rw [heq,pow_two]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((P*Z*P).le_of_opNorm_le hK v) (norm_nonneg _)).trans_eq (by ring))

include hAdj in
theorem actualCropCore_pair_bound {K:ℝ} (_hK:0≤K) (d:Spatial) (v:H) (Z:H→L[ℂ] H)
    (hZ:∀ v:H,Z v=S.cut E (actualCenteredCore X (actualSpatialPair (S:=S) A B 0 d) (X.energy.core he.le v):H))
    (hNorm:‖S.read (actualTransverseCropSymbol E he.le a b c f)*Z*
        S.read (actualTransverseCropSymbol E he.le a b c f)‖≤K):
    ‖⟪(actualCropCore he a b c f S v:H),(actualSpatialPair (S:=S) A B 0 d (actualCropCore he a b c f S v):H)⟫_ℂ‖≤
      (‖A X.fields.vacuum‖^2+‖B X.fields.vacuum‖^2+K)*‖v‖^2:=by
  let u:=actualCropCore he a b c f S v
  let D:=actualSpatialPair (S:=S) A B 0 d
  let ω:=⟪(X.fields.vacuum:H),(D X.fields.vacuum:H)⟫_ℂ
  have hw:‖ω‖≤‖A X.fields.vacuum‖^2+‖B X.fields.vacuum‖^2:=actualSpatialPair_vacuum X A B hAdj 0 d
  have hc:=actualCropCore_centered_read X he a b c f (actualCenteredCore X D) Z hZ hNorm v
  have hEq:⟪(u:H),(D u:H)⟫_ℂ=⟪(u:H),(actualCenteredCore X D u:H)⟫_ℂ+ω*⟪(u:H),(u:H)⟫_ℂ:=by
    unfold actualCenteredCore
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Submodule.coe_sub,
      Submodule.coe_smul_of_tower,inner_sub_right,inner_smul_right]
    abel
  change ‖⟪(u:H),(D u:H)⟫_ℂ‖≤_
  rw [hEq]
  refine (norm_add_le _ _).trans ?_
  have hvac:‖ω*⟪(u:H),(u:H)⟫_ℂ‖≤(‖A X.fields.vacuum‖^2+‖B X.fields.vacuum‖^2)*‖v‖^2:=by
    rw [norm_mul]
    exact mul_le_mul hw ((norm_inner_le_norm _ _).trans
      ((mul_le_mul (actualCropCore_contract he a b c f v) (actualCropCore_contract he a b c f v)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))) (norm_nonneg _) (by positivity)
  exact (add_le_add hc hvac).trans_eq (by ring)
#print axioms XuGap.actualCropCore_shift
#print axioms XuGap.actualCropCore_pair_difference
#print axioms XuGap.actualCropCore_centered_read
#print axioms XuGap.actualCropCore_pair_bound
end XuGap
