import XuGap.OriginalU11RealGenerators851

/-! Exact normalization of the original positive contact coefficient a.
No additional normalization parameter in the coupled physical charges. -/
noncomputable section
open scoped ComplexConjugate InnerProductSpace
namespace XuGap.NativeSchwartz

def originalPhysicalChargeScale851 (a:ℝ):ℂ := Real.sqrt (2/a)

theorem originalChargeScale_real851 (a:ℝ):
    conj (originalPhysicalChargeScale851 a)=originalPhysicalChargeScale851 a:=by
  simp [originalPhysicalChargeScale851]

theorem originalChargeScale_square851 {a:ℝ} (ha:0<a):
    originalPhysicalChargeScale851 a*originalPhysicalChargeScale851 a*(a:ℂ)=2:=by
  have h:Real.sqrt (2/a)*Real.sqrt (2/a)*a=2:=by
    rw [←pow_two,Real.sq_sqrt (by positivity)]
    field_simp
  unfold originalPhysicalChargeScale851
  exact_mod_cast h

theorem originalChargeScale_ne_zero851 {a:ℝ} (ha:0<a):
    originalPhysicalChargeScale851 a≠0:=by
  unfold originalPhysicalChargeScale851
  exact_mod_cast (Real.sqrt_pos.mpr (by positivity:0<2/a)).ne'

variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D:Submodule ℂ H}

theorem originalNormalizeMixed851 {a:ℝ} (ha:0<a)
    (Q B P:Module.End ℂ D)
    (h:Q*B+B*Q=(a:ℂ) • P):
    (originalPhysicalChargeScale851 a • Q)*(originalPhysicalChargeScale851 a • B)+
      (originalPhysicalChargeScale851 a • B)*(originalPhysicalChargeScale851 a • Q)=
      (2:ℂ) • P:=by
  apply LinearMap.ext
  intro x
  have hx:=congrArg (fun A:Module.End ℂ D=>A x) h
  simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply] at hx
  simp only [LinearMap.add_apply,Module.End.mul_apply,LinearMap.smul_apply,map_smul,smul_smul]
  rw [←smul_add,hx,smul_smul,originalChargeScale_square851 ha]

#print axioms XuGap.NativeSchwartz.originalChargeScale_real851
#print axioms XuGap.NativeSchwartz.originalChargeScale_square851
#print axioms XuGap.NativeSchwartz.originalChargeScale_ne_zero851
#print axioms XuGap.NativeSchwartz.originalNormalizeMixed851
end XuGap.NativeSchwartz
