import XuGap.ActualCommonRNSpectralSelectedBorelProductLimit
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





theorem actualSelectedBorelOp_mulCompact (f:FourMomentum→ℂ) (hf:BoundedSymbol f) (g:C_c(FourMomentum,ℂ)):
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (fun p=>f p*g p)=
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f*
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (⇑g):=by
  ext v
  rw [ContinuousLinearMap.mul_apply]
  let E:=actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass
  obtain ⟨c,hu,hv⟩:=actualSelectedBorelOp_commonApprox S B R hMem hA hAR hC hCR hM hMR hS hSR hMass
    (E (⇑g) v) v f hf
  have hp:=actualSelectedBorelOp_productLimit S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v (⇑g) f (fun n=>⇑(c n)) (actualCompactComplex_bounded g) hf (fun n=>actualCompactComplex_bounded (c n)) hv
  have he(n:ℕ):E (fun p=>g p*c n p) v=E (⇑(c n)) (E (⇑g) v):=by
    have e:(fun p=>g p*c n p)=(⇑(c n*g):FourMomentum→ℂ):=by funext p; change g p*c n p=c n p*g p;ring
    rw [e]
    unfold E
    rw [actualSelectedBorelOp_compact S B R hMem hA hAR hC hCR hM hMR hS hSR hMass,
      actualSelectedBorelOp_compact S B R hMem hA hAR hC hCR hM hMR hS hSR hMass,
      actualSelectedBorelOp_compact S B R hMem hA hAR hC hCR hM hMR hS hSR hMass,
      actualCompactSelectedComplexRead_mul S B R hMem hA hC hM hMR,ContinuousLinearMap.mul_apply]
  change Tendsto (fun n=>E (fun p=>g p*c n p) v) atTop (𝓝 (E (fun p=>g p*f p) v)) at hp
  simp_rw [he] at hp
  have e:(fun p=>g p*f p)=(fun p=>f p*g p):=by funext p;ring
  rw [e] at hp
  exact tendsto_nhds_unique hp hu

theorem actualSelectedBorelOp_mul (f g:FourMomentum→ℂ) (hf:BoundedSymbol f) (hg:BoundedSymbol g):
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (fun p=>f p*g p)=
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f*
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass g:=by
  ext v
  rw [ContinuousLinearMap.mul_apply]
  let E:=actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass
  obtain ⟨c,hu,hv⟩:=actualSelectedBorelOp_commonApprox S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v v g hg
  have hp:=actualSelectedBorelOp_productLimit S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f g (fun n=>⇑(c n)) hf hg (fun n=>actualCompactComplex_bounded (c n)) hv
  have he(n:ℕ):E (fun p=>f p*c n p) v=E f (E (⇑(c n)) v):=by
    unfold E
    rw [actualSelectedBorelOp_mulCompact S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f hf (c n),ContinuousLinearMap.mul_apply]
  change Tendsto (fun n=>E (fun p=>f p*c n p) v) atTop (𝓝 (E (fun p=>f p*g p) v)) at hp
  simp_rw [he] at hp
  have hh: Tendsto (fun n=>E f (E (⇑(c n)) v)) atTop (𝓝 (E f (E g v))):=
    (E f).continuous.continuousAt.tendsto.comp hv
  exact tendsto_nhds_unique hp hh
#print axioms XuGap.actualSelectedBorelOp_mulCompact
#print axioms XuGap.actualSelectedBorelOp_mul
end XuGap
