import XuGap.ActualEnergyTranslationGenerator
import XuGap.OriginalU11RawFluxCore851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {H V:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V] (S:JointSpectrum H)
 (L:V→ₗ[ℂ]S.resolution.smooth) (P:Module.End ℂ V)

theorem originalU11RawEnergyWeakRead851
    (hDense:DenseRange (fun v:V=>(L v:H)))
    (hRaw:∀ u v:V,
      HasDerivAt (fun t:ℝ=>⟪(L u:H),S.U (t•coordinateAxis 0) (L v)⟫_ℂ)
        (Complex.I*⟪(L u:H),(L (P v):H)⟫_ℂ) 0)
    (v:V):L (P v)=actualEnergyGenerator S (L v) := by
  let x:H := (L (P v):H)
  let y:H := (actualEnergyGenerator S (L v):H)
  have hEq (u:V):⟪(L u:H),x⟫_ℂ=⟪(L u:H),y⟫_ℂ := by
    have h:=((innerSL ℂ (L u:H)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (actualEnergyTranslationDerivative S (L v))
    have h' : HasDerivAt (fun t:ℝ=>⟪(L u:H),S.U (t•coordinateAxis 0) (L v)⟫_ℂ)
        (Complex.I*⟪(L u:H),y⟫_ℂ) 0 := by simpa [y,inner_smul_right] using h
    exact mul_left_cancel₀ Complex.I_ne_zero ((hRaw u v).unique h')
  have hAll (u:H):⟪u,x⟫_ℂ=⟪u,y⟫_ℂ :=
    hDense.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) hEq
  have hz:=hAll (x-y)
  have hZero : ⟪x-y,x-y⟫_ℂ=0 := by rw [inner_sub_right,hz,sub_self]
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hZero))

#print axioms originalU11RawEnergyWeakRead851
end
end XuGap.NativeSchwartz
