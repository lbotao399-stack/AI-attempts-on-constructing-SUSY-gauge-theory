import XuGap.NativeGridMollifier947
namespace XuGap.NativeGridMollifierScale947
noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.NativeGridCells947 XuGap.NativeGridMollifier947

private theorem bump_rescale (ell:ℝ) (he:0<ell) (x:Position) :
    smoothingBump ell he x=smoothingBump 1 (by norm_num) (ell⁻¹ • x) := by
  rw [ContDiffBump.apply,ContDiffBump.apply]
  change (someContDiffBumpBase Position).toFun ((ell/4)/(ell/8)) ((ell/8)⁻¹ • (x-(fun _=>ell/2 : Position))) =
    (someContDiffBumpBase Position).toFun ((1/4)/(1/8)) ((1/8)⁻¹ • (ell⁻¹ • x-(fun _=>1/2 : Position)))
  congr 1
  · field_simp
    ring
  · funext i
    change (ell/8)⁻¹*(x i-ell/2)=(1/8)⁻¹*(ell⁻¹*x i-1/2)
    field_simp

/-- Literal smooth normalization scales as ell^-4 on the original
four physical real coordinates; the exact volume Jacobian is part
of the proof. -/
theorem smoothingDensity_scale (ell:ℝ) (he:0<ell) (x:Position) :
    smoothingDensity ell he x=(ell^4)⁻¹*smoothingDensity 1 (by norm_num) (ell⁻¹ • x) := by
  have hfin : Module.finrank ℝ Position=4 := by simp [Position]
  have hInt : (∫ x,smoothingBump ell he x)=ell^4*(∫ x,smoothingBump 1 (by norm_num) x) := by
    simp_rw [bump_rescale ell he]
    rw [Measure.integral_comp_smul_of_nonneg volume _ _ (hR:=inv_nonneg.mpr he.le),hfin,inv_pow,inv_inv,smul_eq_mul]
  unfold smoothingDensity ContDiffBump.normed
  rw [hInt,bump_rescale ell he]
  rw [div_mul_eq_div_div]
  ring

end
end XuGap.NativeGridMollifierScale947
#print axioms XuGap.NativeGridMollifierScale947.smoothingDensity_scale
