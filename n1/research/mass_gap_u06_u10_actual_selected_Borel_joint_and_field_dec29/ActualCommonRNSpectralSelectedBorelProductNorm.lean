import XuGap.ActualCommonRNSpectralSelectedBorelSymbolLinear
import XuGap.ActualCommonRNSpectralSelectedBorelLinear
import XuGap.ActualCommonRNSpectralCompactLpLinear
import XuGap.ActualCommonRNSpectralCompactComplexLinear
noncomputable section
open Set MeasureTheory Topology Filter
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






variable (hMass:∀ v:K,actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v univ=ENNReal.ofReal (‖v‖^2))



theorem actualSelectedBorelOp_productNorm (v:K) (f g:FourMomentum→ℂ)
    (hf:BoundedSymbol f) (hg:BoundedSymbol g) (C:ℝ) (hc:∀ p,‖f p‖≤C):
    ‖actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (fun p=>f p*g p) v‖≤
      C*‖actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass g v‖:=by
  let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  have hC0:0≤C:=(norm_nonneg (f 0)).trans (hc 0)
  let mg:=actualSelectedBoundedMemLp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v g hg
  let mp:=actualSelectedBoundedMemLp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v _ (hf.product hg)
  have hgI:Integrable (fun p=>‖g p‖^2) μ:=(memLp_two_iff_integrable_sq_norm mg.1).mp mg
  have hpI:Integrable (fun p=>‖f p*g p‖^2) μ:=(memLp_two_iff_integrable_sq_norm mp.1).mp mp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).mp
  rw [mul_pow,actualSelectedBorelOp_square S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v _ (hf.product hg),
    actualSelectedBorelOp_square S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v _ hg,←integral_const_mul]
  exact integral_mono hpI (hgI.const_mul _) fun p=>by
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc p) _) (sq_nonneg _)
#print axioms XuGap.actualSelectedBorelOp_productNorm
end XuGap
