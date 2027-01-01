import XuGap.OriginalMarkedGaussianChange944
/-! Exact finite Lebesgue scalar dilation Jacobian for any real
Banach-valued strongly measurable integrand. Same old Gaussian
change formula with the actual scalar matrix g I. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
theorem actualOldNativeFiniteScaleLebesgue432 (g:ℝ)(hg:0<g)(f:(I→ℝ)→E)(hf:StronglyMeasurable f):
    (∫ z,f z)=g^(Fintype.card I) • (∫ z,f (g•z)):=by
  let M:Matrix I I ℝ:=g•1
  have hd:M.det=g^(Fintype.card I):=by simp [M,Matrix.det_smul]
  have hM:M.det≠0:=by rw [hd]; exact pow_ne_zero _ hg.ne'
  have hm:Measurable M.toLin':=M.toLin'.continuous_of_finiteDimensional.measurable
  have he:∀z:I→ℝ,M.toLin' z=g•z:=by
    intro z
    change (g•(1:Matrix I I ℝ))*ᵥ z=g•z
    rw [Matrix.smul_mulVec,Matrix.one_mulVec]
  have h:(∫ z,f (M.toLin' z))=|M.det⁻¹| • (∫ z,f z):=by
    rw [←integral_map_of_stronglyMeasurable hm hf,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hM,integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  simp_rw [he,hd,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hg.le _))] at h
  rw [h,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hg.ne'),one_smul]
theorem actualOldNativeFiniteAffineLebesgue432 (g:ℝ)(hg:0<g)(a:I→ℝ)(f:(I→ℝ)→E)(hf:StronglyMeasurable f):
    (∫ z,f z)=g^(Fintype.card I) • (∫ z,f (a+g•z)):=by
  have h:(∫ z,f (a+z))=∫ z,f z:=integral_add_left_eq_self f a
  rw [←h]
  exact actualOldNativeFiniteScaleLebesgue432 g hg (fun z=>f (a+z))
    (hf.comp_measurable (measurable_const.add measurable_id))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFiniteScaleLebesgue432

#print axioms Step17Source.Occupied.Marked.actualOldNativeFiniteAffineLebesgue432
