import XuGap.ActualSpatialAxisRotation
import XuGap.CapTurn
import XuGap.NullChart
noncomputable section
open Real Set Module
open scoped InnerProductSpace
namespace XuGap
def actualNullSpatial (z:ℂ):Spatial:= (1+Complex.normSq z)⁻¹ • (splitPosition (nullChart z)).2
theorem actualNullSpatial_norm (z:ℂ):‖actualNullSpatial z‖=1:=by
  have ht:0<1+Complex.normSq z:=by linarith [Complex.normSq_nonneg z]
  have h:‖(splitPosition (nullChart z)).2‖^2=(1+Complex.normSq z)^2:=by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
    simp_rw [Real.norm_eq_abs,sq_abs]
    change (2*z.re)^2+(-2*z.im)^2+(1-Complex.normSq z)^2=_
    have h:Complex.normSq z=z.re^2+z.im^2:=by rw [Complex.normSq_apply];ring
    rw [h]
    ring
  have h' : ‖(splitPosition (nullChart z)).2‖=1+Complex.normSq z:=
    le_antisymm (le_of_sq_le_sq h.le ht.le) (le_of_sq_le_sq h.ge (norm_nonneg _))
  unfold actualNullSpatial
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),h',inv_mul_cancel₀ ht.ne']
theorem actualNullSpatial_not_antipode (z:ℂ):actualNullSpatial z≠-pole:=by
  intro h
  have hh:=congrArg (fun p:Spatial=>p 2) h
  change (1+Complex.normSq z)⁻¹*(1-Complex.normSq z)=-(1:ℝ) at hh
  have ht:1+Complex.normSq z≠0:=by linarith [Complex.normSq_nonneg z]
  rw [inv_mul_eq_div,div_eq_iff ht] at hh
  linarith
def actualNullRotation (z:ℂ):Spatial≃ₗᵢ[ℝ]Spatial:=
  (Submodule.span ℝ {actualNullSpatial z})ᗮ.reflection.trans
    (Submodule.span ℝ {-actualNullSpatial z-pole})ᗮ.reflection
theorem actualNullRotation_axis (z:ℂ):actualNullRotation z (actualNullSpatial z)=pole:=by
  unfold actualNullRotation
  rw [LinearIsometryEquiv.trans_apply,Submodule.reflection_orthogonal_apply (Submodule.span ℝ {actualNullSpatial z}),
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)]
  exact Submodule.reflection_sub (by rw [norm_neg,actualNullSpatial_norm,pole_norm])
theorem actualNullRotation_det (z:ℂ):(actualNullRotation z).toLinearEquiv.det=1:=by
  have hn:actualNullSpatial z≠0:=by apply norm_ne_zero_iff.mp;rw [actualNullSpatial_norm];norm_num
  have hn':-actualNullSpatial z-pole≠0:=by
    intro h
    apply actualNullSpatial_not_antipode z
    apply neg_injective
    rw [neg_neg]
    exact sub_eq_zero.mp h
  unfold actualNullRotation
  rw [LinearIsometryEquiv.toLinearEquiv_trans,LinearEquiv.det_trans,
    Submodule.linearEquiv_det_reflection,Submodule.linearEquiv_det_reflection,
    Submodule.orthogonal_orthogonal,Submodule.orthogonal_orthogonal,
    finrank_span_singleton hn,finrank_span_singleton hn']
  norm_num
theorem actualNullRotation_chart (z:ℂ):
    actualSpatialAxes (actualNullRotation z) (nullChart z)=(1+Complex.normSq z) • nullChart 0:=by
  have ht:1+Complex.normSq z≠0:=by linarith [Complex.normSq_nonneg z]
  have h: (splitPosition (nullChart z)).2=(1+Complex.normSq z) • actualNullSpatial z:=by
    unfold actualNullSpatial
    rw [smul_inv_smul₀ ht]
  change jointVector (spatialTurn (actualNullRotation z) (splitPosition (nullChart z)))=_
  rw [←actualJointVector_split (nullChart 0),←map_smul]
  congr 1
  apply Prod.ext
  · change 1+Complex.normSq z=(1+Complex.normSq z)*(1+Complex.normSq 0)
    simp
  · change (actualNullRotation z) (splitPosition (nullChart z)).2= (1+Complex.normSq z) • (splitPosition (nullChart 0)).2
    rw [h,map_smul,actualNullRotation_axis]
    congr 1
    ext i;fin_cases i <;> simp [nullChart,pole,splitPosition]
#print axioms XuGap.actualNullSpatial_norm
#print axioms XuGap.actualNullSpatial_not_antipode
#print axioms XuGap.actualNullRotation_axis
#print axioms XuGap.actualNullRotation_det
#print axioms XuGap.actualNullRotation_chart
end XuGap
