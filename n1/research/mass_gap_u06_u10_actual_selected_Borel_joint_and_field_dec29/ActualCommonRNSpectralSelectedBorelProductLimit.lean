import XuGap.ActualCommonRNSpectralSelectedBorelProductNorm
import XuGap.ActualCommonRNSpectralSelectedBorelLinear
import XuGap.ActualCommonRNSpectralCompactLpLinear
import XuGap.ActualCommonRNSpectralCompactComplexLinear
noncomputable section
open Set MeasureTheory Topology Filter Filter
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




/-- At a fixed actual vector, strong convergence of Borel reads is
stable under multiplication of symbols by a fixed bounded multiplier. -/
theorem actualSelectedBorelOp_productLimit (v:K) (f g:FourMomentum→ℂ) (gseq:ℕ→FourMomentum→ℂ)
    (hf:BoundedSymbol f) (hg:BoundedSymbol g) (hs:∀ n,BoundedSymbol (gseq n))
    (hLim:Tendsto (fun n=>actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (gseq n) v) atTop
      (𝓝 (actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass g v))):
    Tendsto (fun n=>actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (fun p=>f p*gseq n p) v) atTop
      (𝓝 (actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (fun p=>f p*g p) v)):=by
  obtain ⟨C,hC0⟩:=hf.2
  rw [tendsto_iff_norm_sub_tendsto_zero] at hLim ⊢
  have hlimC:=(show Tendsto (fun _:ℕ=>C) atTop (𝓝 C) from tendsto_const_nhds).mul hLim
  rw [mul_zero] at hlimC
  apply squeeze_zero (fun n=>norm_nonneg _) _ hlimC
  intro n
  rw [←ContinuousLinearMap.sub_apply,←actualSelectedBorelOp_sub S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ _ (hf.product (hs n)) (hf.product hg)]
  have e:(fun p=>f p*gseq n p-f p*g p)=(fun p=>f p*(gseq n p-g p)):=by funext p; ring
  rw [e]
  apply (actualSelectedBorelOp_productNorm S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v _ _ hf ((hs n).diff hg) C hC0).trans
  rw [actualSelectedBorelOp_sub S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ _ (hs n) hg,ContinuousLinearMap.sub_apply]
#print axioms XuGap.actualSelectedBorelOp_productLimit
end XuGap
