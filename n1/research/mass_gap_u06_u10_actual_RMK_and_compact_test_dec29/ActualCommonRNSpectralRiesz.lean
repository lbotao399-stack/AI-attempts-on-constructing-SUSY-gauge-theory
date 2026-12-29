import XuGap.ActualCommonRNSpectralCompactAction
noncomputable section
open Set MeasureTheory Topology
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
 (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)
 (R:closure (range B)→K→L[ℂ]K)
 (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))
 (hA:∀ x y:closure (range B), (x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
 (hAR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hA x y⟩=R x+R y)
 (hC:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B))
 (hCR:∀ c:ℂ,∀ x:closure (range B),R ⟨c•(x:H→L[ℂ]H),hC c x⟩=c•R x)
 (hM:∀ x y:closure (range B), (x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
 (hMR:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hM x y⟩=R x*R y)
 (hS:∀ x:closure (range B), star (x:H→L[ℂ]H)∈closure (range B))
 (hSR:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hS x⟩=star (R x))

omit [CompleteSpace H] [CompleteSpace K] in
def actualSelectedCompactFunctional (v:K):C_c(FourMomentum,ℝ)→ₗ[ℝ]ℝ where
  toFun f:=(⟪v,actualCompactSelectedRead S B R hMem f v⟫_ℂ).re
  map_add' f g:=by rw [actualCompactSelectedRead_add S B R hMem hA hAR,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  map_smul' c f:=by
    rw [actualCompactSelectedRead_smul S B R hMem hC hCR,ContinuousLinearMap.smul_apply,inner_smul_right]
    simp

include hMR hSR in
theorem actualSelectedCompactFunctional_nonneg (v:K) (f:C_c(FourMomentum,ℝ)) (hf:0≤f):
    0≤actualSelectedCompactFunctional S B R hMem hA hAR hC hCR v f:=by
  let g:=actualCompactRealSqrt f
  have he:g*g=f:=actualCompactRealSqrt_sq f hf
  change 0≤(⟪v,actualCompactSelectedRead S B R hMem f v⟫_ℂ).re
  rw [←he,actualCompactSelectedRead_mul S B R hMem hM hMR,ContinuousLinearMap.mul_apply]
  have hstar:=actualCompactSelectedRead_star S B R hMem hS hSR g
  rw [ContinuousLinearMap.star_eq_adjoint] at hstar
  rw [←hstar,ContinuousLinearMap.adjoint_inner_right]
  rw [hstar]
  exact inner_self_nonneg (𝕜:=ℂ) (x:=actualCompactSelectedRead S B R hMem g v)

/-- Actual selected scalar spectral measure on four-momentum, not an
independently postulated fiber spectral measure. The compact read is
the norm extension of the original S.read through the same RN closure. -/
def actualSelectedCompactMeasure (v:K):Measure FourMomentum:=
  RealRMK.rieszMeasure (actualSelectedCompactFunctional_nonneg S B R hMem hA hAR hC hCR hM hMR hS hSR v)

include hMR hSR in
theorem actualSelectedCompactMeasure_read (v:K) (f:C_c(FourMomentum,ℝ)):
    (∫ p,f p ∂actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v)=
      (⟪v,actualCompactSelectedRead S B R hMem f v⟫_ℂ).re:=by
  exact RealRMK.integral_rieszMeasure _ f

#print axioms XuGap.actualSelectedCompactFunctional_nonneg
#print axioms XuGap.actualSelectedCompactMeasure_read
end XuGap
