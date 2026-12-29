import XuGap.ActualCommonRNSpectralRiesz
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


include hMR hSR in
/-- The exact Hilbert square norm equals the compact L² integral on the
constructed same actual scalar measure. -/
theorem actualSelectedCompactMeasure_square (v:K) (f:C_c(FourMomentum,ℝ)):
    ‖actualCompactSelectedRead S B R hMem f v‖^2=
      ∫ q,(f q)^2 ∂actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v:=by
  have ht:=actualSelectedCompactMeasure_read S B R hMem hA hAR hC hCR hM hMR hS hSR v (f*f)
  change (∫ q,f q*f q ∂actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v)=_ at ht
  simp_rw [←pow_two] at ht
  rw [ht,actualCompactSelectedRead_mul S B R hMem hM hMR,ContinuousLinearMap.mul_apply]
  have hs:=actualCompactSelectedRead_star S B R hMem hS hSR f
  rw [ContinuousLinearMap.star_eq_adjoint] at hs
  rw [←hs,ContinuousLinearMap.adjoint_inner_right,hs]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
#print axioms XuGap.actualSelectedCompactMeasure_square
end XuGap
