import XuGap.ActualCommonRNSpectralSelectedBorelOp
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


theorem actualSelectedBorelOp_sub (f g:FourMomentum→ℂ) (hf:BoundedSymbol f) (hg:BoundedSymbol g):
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (fun p=>f p-g p)=
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f-
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass g:=by
  ext v
  rw [ContinuousLinearMap.sub_apply,actualSelectedBorelOp_apply S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ (hf.diff hg),
    actualSelectedBorelOp_apply S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ hf,
    actualSelectedBorelOp_apply S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ hg]
  unfold actualSelectedBorelVector
  rw [←map_sub,←MemLp.toLp_sub]
  rfl

theorem actualSelectedBorelOp_scale (c:ℂ) (f:FourMomentum→ℂ) (hf:BoundedSymbol f):
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (fun p=>c*f p)=
    c•actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f:=by
  ext v
  rw [ContinuousLinearMap.smul_apply,actualSelectedBorelOp_apply S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ (hf.scale c),
    actualSelectedBorelOp_apply S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ hf]
  unfold actualSelectedBorelVector
  rw [←map_smul,←MemLp.toLp_const_smul]
  rfl

theorem actualSelectedBorelOp_compact (f:C_c(FourMomentum,ℂ)):
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (⇑f)=
    actualCompactSelectedComplexRead S B R hMem hA hC f:=by
  ext v
  rw [actualSelectedBorelOp_apply S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ (actualCompactComplex_bounded f)]
  unfold actualSelectedBorelVector
  let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  letI:μ.Regular:=by dsimp [μ,actualSelectedCompactMeasure,RealRMK.rieszMeasure];infer_instance
  change actualSelectedSpectralLp S B R hMem hA hAR hC hCR hM hMR hS hSR v (actualCompactToLp μ f)=_
  exact (Classical.choose_spec (actualSelectedSpectralLp_linear S B R hMem hA hAR hC hCR hM hMR hS hSR v)).2 f

theorem actualSelectedBorelOp_zero:
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass (fun _=>0)=0:=by
  have h:BoundedSymbol (fun _=>(0:ℂ)):=⟨measurable_const,0,fun _=>by simp⟩
  apply norm_eq_zero.mp
  exact le_antisymm (actualSelectedBorelOp_cost S B R hMem hA hAR hC hCR hM hMR hS hSR hMass _ h 0 (fun _=>by simp)) (norm_nonneg _)

#print axioms XuGap.actualSelectedBorelOp_sub
#print axioms XuGap.actualSelectedBorelOp_scale
#print axioms XuGap.actualSelectedBorelOp_compact
#print axioms XuGap.actualSelectedBorelOp_zero
end XuGap
