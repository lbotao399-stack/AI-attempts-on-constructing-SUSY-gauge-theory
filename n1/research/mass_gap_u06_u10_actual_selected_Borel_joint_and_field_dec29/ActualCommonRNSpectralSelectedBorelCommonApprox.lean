import XuGap.ActualCommonRNSpectralSelectedBorelSymbolLinear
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



/-- One actual compact approximation acts strongly on two prescribed
actual common-fiber vectors simultaneously. -/
theorem actualSelectedBorelOp_commonApprox (u v:K) (f:FourMomentum→ℂ) (hf:BoundedSymbol f):
    ∃ c:ℕ→(C_c(FourMomentum,ℂ)),
      Tendsto (fun n=>actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (⇑(c n)) u) atTop
        (𝓝 (actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f u))∧
      Tendsto (fun n=>actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (⇑(c n)) v) atTop
        (𝓝 (actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f v)):=by
  let μ:=fun v:K=>actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  letI reg (x:K):(μ x).Regular:=by
    dsimp [μ,actualSelectedCompactMeasure,RealRMK.rieszMeasure]
    infer_instance
  letI fin (x:K):IsFiniteMeasure (μ x):=⟨by rw [show μ x univ=ENNReal.ofReal (‖x‖^2) from hMass x];exact ENNReal.ofReal_lt_top⟩
  let ν:=μ u+μ v
  letI:IsFiniteMeasure ν:=by dsimp [ν];infer_instance
  letI:ν.Regular:=inferInstance
  obtain ⟨c,hc⟩:=actualSharedLpApprox ν f hf
  let m:=fun x:K=>actualSelectedBoundedMemLp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass x f hf
  have tu:=actualSelectedBorelVector_approx S B R hMem hA hAR hC hCR hM hMR hS hSR hMass u f hf c (hc (μ u) (Measure.le_add_right (le_refl _)) (m u))
  have tv:=actualSelectedBorelVector_approx S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf c (hc (μ v) (Measure.le_add_left (le_refl _)) (m v))
  refine ⟨c,?_,?_⟩
  · simp_rw [actualSelectedBorelOp_compact S B R hMem hA hAR hC hCR hM hMR hS hSR hMass,
      actualSelectedBorelOp_apply S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f hf]
    exact tu
  · simp_rw [actualSelectedBorelOp_compact S B R hMem hA hAR hC hCR hM hMR hS hSR hMass,
      actualSelectedBorelOp_apply S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f hf]
    exact tv
#print axioms XuGap.actualSelectedBorelOp_commonApprox
end XuGap
