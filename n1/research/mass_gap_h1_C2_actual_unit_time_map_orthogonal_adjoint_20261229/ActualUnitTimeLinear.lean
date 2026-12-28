import XuGap.ActualUnitTimeMap
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (y:Spatial)
omit [CompleteSpace H] in
theorem actualSmoothCore_inner_ext (S:JointSpectrum H) {v w:S.resolution.smooth}
    (h:∀ u:S.resolution.smooth,⟪(u:H),(v:H)⟫_ℂ=⟪(u:H),(w:H)⟫_ℂ):v=w:=by
  have hh:=h (v-w)
  have hz:⟪((v-w:S.resolution.smooth):H),((v-w:S.resolution.smooth):H)⟫_ℂ=0:=by
    rw [Submodule.coe_sub,inner_sub_right]
    change ⟪((v-w:S.resolution.smooth):H),(v:H)⟫_ℂ-⟪((v-w:S.resolution.smooth):H),(w:H)⟫_ℂ=0
    rw [hh,sub_self]
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp hz))
omit [CompleteSpace H] in
theorem actualUnitTimeRead_integrable (f:TimeTest) (u v:S.resolution.smooth):
    Integrable (fun t:ℝ=>f t*F.read (t • axis 0+spaceVector y) u v):=by
  have hc:Continuous (fun t:ℝ=>t • axis 0+spaceVector y):=by fun_prop
  simpa only [mul_comm] using f.integrable.bdd_mul' ((F.continuous u v).comp hc).aestronglyMeasurable
    (Eventually.of_forall fun t=>F.bound _ u v)
include hTranslate in
theorem actualUnitTimeMap_add (f g:TimeTest):
    actualUnitTimeMap F y (f+g)=actualUnitTimeMap F y f+actualUnitTimeMap F y g:=by
  apply LinearMap.ext
  intro v
  apply actualSmoothCore_inner_ext S
  intro u
  rw [LinearMap.add_apply,Submodule.coe_add,inner_add_right,actualUnitTimeMap_matrix F hTranslate,
    actualUnitTimeMap_matrix F hTranslate,actualUnitTimeMap_matrix F hTranslate]
  simp_rw [SchwartzMap.add_apply,add_mul]
  exact integral_add (actualUnitTimeRead_integrable F y f u v) (actualUnitTimeRead_integrable F y g u v)
include hTranslate in
theorem actualUnitTimeMap_smul (c:ℂ) (f:TimeTest):
    actualUnitTimeMap F y (c • f)=c • actualUnitTimeMap F y f:=by
  apply LinearMap.ext
  intro v
  apply actualSmoothCore_inner_ext S
  intro u
  rw [LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,actualUnitTimeMap_matrix F hTranslate,
    actualUnitTimeMap_matrix F hTranslate]
  simp_rw [SchwartzMap.smul_apply,smul_eq_mul,mul_assoc]
  exact integral_const_mul c _
def actualUnitTimeLinear:TimeTest→ₗ[ℂ]Module.End ℂ S.resolution.smooth where
  toFun:=actualUnitTimeMap F y
  map_add':=actualUnitTimeMap_add F hTranslate y
  map_smul':=actualUnitTimeMap_smul F hTranslate y
#print axioms XuGap.actualSmoothCore_inner_ext
#print axioms XuGap.actualUnitTimeRead_integrable
#print axioms XuGap.actualUnitTimeMap_add
#print axioms XuGap.actualUnitTimeMap_smul
#print axioms XuGap.actualUnitTimeLinear
end XuGap
