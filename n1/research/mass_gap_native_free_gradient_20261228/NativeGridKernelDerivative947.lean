import XuGap.NativeGridMollifierScale947
namespace XuGap.NativeGridKernelDerivative947
noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridMollifier947 XuGap.NativeGridMollifierScale947

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chain rule for scalar dilation of the argument and output, in the
actual finite-dimensional normed chart. -/
theorem fderiv_dilation (f:Position→E) (hf:Differentiable ℝ f) (a b:ℝ) (x:Position) :
    fderiv ℝ (fun y=>a • f (b • y)) x=(a*b) • fderiv ℝ f (b • x) := by
  let B : Position→L[ℝ] Position := b • ContinuousLinearMap.id ℝ Position
  have h := (((hf (b • x)).hasFDerivAt.comp x B.hasFDerivAt).const_smul a).fderiv
  change fderiv ℝ (fun y=>a • f (b • y)) x=
    a • ((fderiv ℝ f (b • x)).comp B) at h
  rw [h]
  apply ContinuousLinearMap.ext
  intro y
  simp [B,smul_smul]

theorem smoothingDensity_fderiv_scale (ell:ℝ) (he:0<ell) (x:Position) :
    fderiv ℝ (smoothingDensity ell he) x=
      (ell^5)⁻¹ • fderiv ℝ (smoothingDensity 1 (by norm_num)) (ell⁻¹ • x) := by
  have h : smoothingDensity ell he=fun x=>(ell^4)⁻¹ • smoothingDensity 1 (by norm_num) (ell⁻¹ • x) := by
    funext x
    exact smoothingDensity_scale ell he x
  rw [h,fderiv_dilation _ ((smoothingDensity_contDiff 1 (by norm_num) 1).differentiable (by norm_num))]
  rw [←mul_inv,←pow_succ]

theorem smoothingDensity_fderiv2_scale (ell:ℝ) (he:0<ell) (x:Position) :
    fderiv ℝ (fderiv ℝ (smoothingDensity ell he)) x=
      (ell^6)⁻¹ • fderiv ℝ (fderiv ℝ (smoothingDensity 1 (by norm_num))) (ell⁻¹ • x) := by
  have h : fderiv ℝ (smoothingDensity ell he)=fun x=>(ell^5)⁻¹ • fderiv ℝ (smoothingDensity 1 (by norm_num)) (ell⁻¹ • x) := by
    funext x
    exact smoothingDensity_fderiv_scale ell he x
  rw [h,fderiv_dilation _ (((smoothingDensity_contDiff 1 (by norm_num) 2).fderiv_right (by norm_num : 1+1≤(2:WithTop ℕ∞))).differentiable (by norm_num))]
  rw [←mul_inv,←pow_succ]

/-- Exact dimension-four L¹ scaling of the second derivative of the
normalizing bump. In particular no unknown ell-dependent constants
can spoil the native n^-1 ell^-2 Taylor estimate. -/
theorem smoothingDensity_fderiv2_L1_scale (ell:ℝ) (he:0<ell) :
    (∫ x,‖fderiv ℝ (fderiv ℝ (smoothingDensity ell he)) x‖)=
      ell⁻¹^2*(∫ x,‖fderiv ℝ (fderiv ℝ (smoothingDensity 1 (by norm_num))) x‖) := by
  have hfin : Module.finrank ℝ Position=4:=by simp [Position]
  have hpt (x:Position) : ‖fderiv ℝ (fderiv ℝ (smoothingDensity ell he)) x‖=
      (ell^6)⁻¹*‖fderiv ℝ (fderiv ℝ (smoothingDensity 1 (by norm_num))) (ell⁻¹ • x)‖ := by
    rw [smoothingDensity_fderiv2_scale ell he]
    let v := fderiv ℝ (fderiv ℝ (smoothingDensity 1 (by norm_num))) (ell⁻¹ • x)
    change ‖(ell^6)⁻¹ • v‖=(ell^6)⁻¹*‖v‖
    have hc : 0<(ell^6)⁻¹ := by positivity
    apply le_antisymm
    · have hh := ContinuousLinearMap.opNorm_smul_le ((ell^6)⁻¹:ℝ) v
      rw [Real.norm_eq_abs,abs_of_pos hc] at hh
      exact hh
    · have h := ContinuousLinearMap.opNorm_smul_le (ell^6) ((ell^6)⁻¹ • v)
      rw [smul_smul,mul_inv_cancel₀ (by positivity : ell^6≠0),one_smul,Real.norm_of_nonneg (by positivity : 0≤ell^6)] at h
      apply (mul_le_mul_left (show 0<ell^6 by positivity)).mp
      rw [←mul_assoc,mul_inv_cancel₀ (by positivity : ell^6≠0),one_mul]
      exact h
  simp_rw [hpt]
  rw [integral_const_mul]
  have hI:=Measure.integral_comp_smul_of_nonneg (volume:Measure Position)
    (fun x:Position=>‖fderiv ℝ (fderiv ℝ (smoothingDensity 1 (by norm_num))) x‖) ell⁻¹ (hR:=inv_nonneg.mpr he.le)
  rw [hI,hfin,inv_pow,inv_inv,smul_eq_mul]
  field_simp; ring

end
end XuGap.NativeGridKernelDerivative947
#print axioms XuGap.NativeGridKernelDerivative947.fderiv_dilation
#print axioms XuGap.NativeGridKernelDerivative947.smoothingDensity_fderiv_scale
#print axioms XuGap.NativeGridKernelDerivative947.smoothingDensity_fderiv2_scale
#print axioms XuGap.NativeGridKernelDerivative947.smoothingDensity_fderiv2_L1_scale
