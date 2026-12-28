import XuGap.ActualDilatedCoreEquiv
import XuGap.ActualPointFormFromWeightedRead
noncomputable section
open Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H) (r:ℝ) (hr:0<r) (F:PointForm S.resolution.pieces) (c:ℂ)
def actualDilatedPointRead (x:Momentum):
    (actualDilatedSpectrum S r hr).resolution.smooth→ₗ⋆[ℂ](actualDilatedSpectrum S r hr).resolution.smooth→ₗ[ℂ]ℂ where
  toFun u:=c • ((F.read (r • x) ((actualDilatedCoreEquiv S r hr).symm u)).comp (actualDilatedCoreEquiv S r hr).symm.toLinearMap)
  map_add' u v:=by ext w;simp [smul_add,mul_add]
  map_smul' z u:=by
    ext w
    simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, LinearMap.comp_apply,smul_eq_mul]
    ring
theorem actualDilatedPointRead_cont (u v:(actualDilatedSpectrum S r hr).resolution.smooth):
    Continuous (fun x=>actualDilatedPointRead S r hr F c x u v):=
  continuous_const.mul ((F.continuous ((actualDilatedCoreEquiv S r hr).symm u) ((actualDilatedCoreEquiv S r hr).symm v)).comp
    (continuous_const.smul continuous_id))
theorem actualDilatedPointRead_bound (x:Momentum) (u v:(actualDilatedSpectrum S r hr).resolution.smooth):
    ‖actualDilatedPointRead S r hr F c x u v‖≤
      (16*‖c‖*F.C*(1+r⁻¹)^(2*(F.m+2)))*
      (actualDilatedSpectrum S r hr).resolution.pieces.p (2+(F.m+2)) u*
      (actualDilatedSpectrum S r hr).resolution.pieces.p (2+(F.m+2)) v:=by
  change ‖c*(F.read (r • x) ((actualDilatedCoreEquiv S r hr).symm u) ((actualDilatedCoreEquiv S r hr).symm v))‖≤_
  rw [norm_mul]
  have h:=F.nonneg
  refine (mul_le_mul_of_nonneg_left (F.bound _ _ _) (norm_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
    (actualDilatedCoreEquiv_inv_p S r hr (F.m+2) u) (by positivity))
    (actualDilatedCoreEquiv_inv_p S r hr (F.m+2) v) (by positivity) (by positivity)) (norm_nonneg _)).trans_eq ?_
  rw [two_mul,pow_add]
  ring
variable [CompleteSpace H]
def actualDilatedPointForm:PointForm (actualDilatedSpectrum S r hr).resolution.pieces:=
  actualPointForm_fromWeightedRead (actualDilatedSpectrum S r hr)
    (actualDilatedPointRead S r hr F c) (actualDilatedPointRead_cont S r hr F c)
    (by have h:=F.nonneg;positivity) (actualDilatedPointRead_bound S r hr F c)
theorem actualDilatedPointForm_origin (e:ℝ):
    physicalPoint (actualDilatedPointForm S r hr F c) e 0=c • physicalPoint F (e/r) 0:=by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,physicalPoint_element,physicalPoint_element]
  change c * F.read (r • (0:Momentum)) ((actualDilatedCoreEquiv S r hr).symm (((actualDilatedSpectrum S r hr).input e).includeBand u))
    ((actualDilatedCoreEquiv S r hr).symm (((actualDilatedSpectrum S r hr).input e).includeBand v))=_
  have h (w:H): (actualDilatedCoreEquiv S r hr).symm (((actualDilatedSpectrum S r hr).input e).includeBand w)=(S.input (e/r)).includeBand w:=by
    apply Subtype.ext
    change (actualDilatedSpectrum S r hr).cut e w=S.cut (e/r) w
    rw [actualDilatedSpectrum_cut]
  rw [smul_zero,h,h]
#print axioms XuGap.actualDilatedPointRead
#print axioms XuGap.actualDilatedPointRead_cont
#print axioms XuGap.actualDilatedPointRead_bound
#print axioms XuGap.actualDilatedPointForm
#print axioms XuGap.actualDilatedPointForm_origin
end XuGap
