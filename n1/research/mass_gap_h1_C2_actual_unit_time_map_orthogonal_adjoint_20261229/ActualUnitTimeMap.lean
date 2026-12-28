import XuGap.ActualPointTimeMapMatrixFull
import XuGap.ActualAdjointPointForm
import XuGap.TimeTelescope
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap ComplexConjugate
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (y:Spatial)
def actualTimeTestConj (f:TimeTest):TimeTest:=
  SchwartzMap.bilinLeftCLM ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)
    (Function.HasTemperateGrowth.const (E:=ℝ) (1:ℂ)) f
theorem actualTimeTestConj_apply (f:TimeTest) (t:ℝ):actualTimeTestConj f t=conj (f t):=by
  change conj (f t)*(1:ℂ)=_
  exact mul_one _
def actualUnitTimeMap (f:TimeTest):Module.End ℂ S.resolution.smooth:=
  (actualPointTimeMap F (timeDilate f 2) y).linear S.resolution
include hTranslate in
theorem actualUnitTimeMap_matrix (f:TimeTest) (u v:S.resolution.smooth):
    ⟪(u:H),(actualUnitTimeMap F y f v:H)⟫_ℂ=
      ∫ t:ℝ,f t*F.read (t • axis 0+spaceVector y) u v:=by
  rw [actualUnitTimeMap,actualPointTimeMap_matrix_full F hTranslate]
  have h (t:ℝ):timeDilate f 2 t*F.read ((2*t) • axis 0+spaceVector y) u v=
      (2:ℝ) • (f (2*t)*F.read ((2*t) • axis 0+spaceVector y) u v):=by
    rw [timeDilate_apply _ (by norm_num:0<(2:ℝ)),smul_mul_assoc]
  simp_rw [h]
  rw [time_change_scale (fun t=>f t*F.read (t • axis 0+spaceVector y) u v) (by norm_num:0<(2:ℝ))]
theorem actualUnitTimeMap_regular (f:TimeTest):ActualSeminormRegular S (actualUnitTimeMap F y f):=
  actualRapidBandMap_semiregular S _
include hTranslate in
theorem actualUnitTimeMap_formal (f:TimeTest) (u v:S.resolution.smooth):
    ⟪(actualUnitTimeMap F y f u:H),(v:H)⟫_ℂ=
      ⟪(u:H),(actualUnitTimeMap (actualAdjointPointForm F) y (actualTimeTestConj f) v:H)⟫_ℂ:=by
  rw [←inner_conj_symm,actualUnitTimeMap_matrix F hTranslate y f v u,←integral_conj,
    actualUnitTimeMap_matrix (actualAdjointPointForm F) (actualAdjointPointForm_translate F hTranslate)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_mul,actualTimeTestConj_apply,actualAdjointPointForm_matrix]
  rfl
include hTranslate in
theorem actualPointTimeMap_formal (f:TimeTest) (u v:S.resolution.smooth):
    ⟪((actualPointTimeMap F f y).linear S.resolution u:H),(v:H)⟫_ℂ=
      ⟪(u:H),((actualPointTimeMap (actualAdjointPointForm F) (actualTimeTestConj f) y).linear S.resolution v:H)⟫_ℂ:=by
  rw [←inner_conj_symm,actualPointTimeMap_matrix_full F hTranslate f y v u,←integral_conj,
    actualPointTimeMap_matrix_full (actualAdjointPointForm F) (actualAdjointPointForm_translate F hTranslate)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_mul,actualTimeTestConj_apply,actualAdjointPointForm_matrix]
  rfl
#print axioms XuGap.actualPointTimeMap_formal
#print axioms XuGap.actualTimeTestConj_apply
#print axioms XuGap.actualUnitTimeMap_matrix
#print axioms XuGap.actualUnitTimeMap_regular
#print axioms XuGap.actualUnitTimeMap_formal
end XuGap
