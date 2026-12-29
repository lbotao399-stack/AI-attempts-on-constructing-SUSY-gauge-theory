import XuGap.ActualCommonRNSpectralSelectedBorelMul
import XuGap.CyclicMultiplier
import XuGap.ActualCommonRNSpectralSelectedBorelCommonApprox
import XuGap.ActualCommonRNSpectralCompactComplexMul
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






theorem actualSelectedBorelOp_conjLimit (v:K) (f:FourMomentum→ℂ) (c:ℕ→(C_c(FourMomentum,ℂ))) (hf:BoundedSymbol f)
    (hLim:Tendsto (fun n=>actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (⇑(c n)) v) atTop
      (𝓝 (actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f v))):
    Tendsto (fun n=>actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (⇑(actualCompactComplexConj (c n))) v) atTop
      (𝓝 (actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (fun p=>star (f p)) v)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hLim ⊢
  have he(n:ℕ):‖actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (⇑(actualCompactComplexConj (c n))) v-
      actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (fun p=>star (f p)) v‖=
      ‖actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (⇑(c n)) v-
      actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f v‖:=by
    rw [←ContinuousLinearMap.sub_apply,←ContinuousLinearMap.sub_apply,
      ←actualSelectedBorelOp_sub S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ _ (actualCompactComplex_bounded (actualCompactComplexConj (c n))) hf.conjugate,
      ←actualSelectedBorelOp_sub S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ _ (actualCompactComplex_bounded (c n)) hf]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [actualSelectedBorelOp_square S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v _ ((actualCompactComplex_bounded (actualCompactComplexConj (c n))).diff hf.conjugate),
      actualSelectedBorelOp_square S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v _ ((actualCompactComplex_bounded (c n)).diff hf)]
    congr 1
    funext p
    change ‖star (c n p)-star (f p)‖^2=‖c n p-f p‖^2
    rw [←star_sub,norm_star]
  simpa only [he] using hLim

theorem actualSelectedBorelOp_starLaw (f:FourMomentum→ℂ) (hf:BoundedSymbol f) (u v:K):
    ⟪actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f u,v⟫_ℂ=
    ⟪u,actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (fun p=>star (f p)) v⟫_ℂ:=by
  let E:=actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass
  obtain ⟨c,hu,hv⟩:=actualSelectedBorelOp_commonApprox S B R hMem hA hAR hC hCR hM hMR hS hSR hMass u v f hf
  have hc:=actualSelectedBorelOp_conjLimit S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f c hf hv
  have hL:Continuous (fun x:K=>⟪x,v⟫_ℂ):=by fun_prop
  have hR:Continuous (fun x:K=>⟪u,x⟫_ℂ):=by fun_prop
  have h1:=hL.continuousAt.tendsto.comp hu
  have h2:=hR.continuousAt.tendsto.comp hc
  have he(n:ℕ):⟪E (⇑(c n)) u,v⟫_ℂ=⟪u,E (⇑(actualCompactComplexConj (c n))) v⟫_ℂ:=by
    unfold E
    rw [actualSelectedBorelOp_compact S B R hMem hA hAR hC hCR hM hMR hS hSR hMass,
      actualSelectedBorelOp_compact S B R hMem hA hAR hC hCR hM hMR hS hSR hMass,
      actualCompactSelectedComplexRead_star S B R hMem hA hC hS hSR,
      ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  change Tendsto (fun n=>⟪E (⇑(c n)) u,v⟫_ℂ) atTop (𝓝 ⟪E f u,v⟫_ℂ) at h1
  simp_rw [he] at h1
  exact tendsto_nhds_unique h1 h2

#print axioms XuGap.actualSelectedBorelOp_conjLimit
#print axioms XuGap.actualSelectedBorelOp_starLaw
end XuGap
