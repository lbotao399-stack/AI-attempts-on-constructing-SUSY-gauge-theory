import XuGap.ActualShiftedSmoothCore
import XuGap.ActualTransverseCrop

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
  rw [actualCropCore_value,←mul_apply_eq_comp,actualTransverseCrop_inside]

end XuGap
