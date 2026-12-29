import XuGap.ActualCommonRNSpectralSelectedBorelCost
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

/-- Construct bounded Borel operator on the ACTUAL selected physical
carrier from its scalar-vector L² reads. Linearity in v is established
by common compact approximants for the sum of scalar measures. -/
def actualSelectedBorelOp (f:FourMomentum→ℂ):K→L[ℂ]K:=by
  classical
  exact
    if hf:BoundedSymbol f then
      let L:K→ₗ[ℂ]K:=
        ⟨⟨fun v=>actualSelectedBorelVector S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf,
          fun u v=>actualSelectedBorelVector_add S B R hMem hA hAR hC hCR hM hMR hS hSR hMass u v f hf⟩,
          fun z v=>actualSelectedBorelVector_smul S B R hMem hA hAR hC hCR hM hMR hS hSR hMass z v f hf⟩
      L.mkContinuous (Classical.choose hf.2) (fun v=>actualSelectedBorelVector_cost S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf _ (Classical.choose_spec hf.2))
    else 0

theorem actualSelectedBorelOp_apply (f:FourMomentum→ℂ) (hf:BoundedSymbol f) (v:K):
    actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f v=
      actualSelectedBorelVector S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf:=by
  unfold actualSelectedBorelOp
  rw [dif_pos hf]
  rfl

theorem actualSelectedBorelOp_cost (f:FourMomentum→ℂ) (hf:BoundedSymbol f) (C:ℝ) (hC0:∀ q,‖f q‖≤C):
    ‖actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f‖≤C:=by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (f 0)).trans (hC0 0)) fun v=>?_
  rw [actualSelectedBorelOp_apply S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f hf]
  exact actualSelectedBorelVector_cost S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf C hC0

theorem actualSelectedBorelOp_square (v:K) (f:FourMomentum→ℂ) (hf:BoundedSymbol f):
    ‖actualSelectedBorelOp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f v‖^2=
      ∫ q,‖f q‖^2 ∂actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v:=by
  rw [actualSelectedBorelOp_apply S B R hMem hA hAR hC hCR hM hMR hS hSR hMass f hf]
  exact actualSelectedBorelVector_square S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf

#print axioms XuGap.actualSelectedBorelOp_apply
#print axioms XuGap.actualSelectedBorelOp_cost
#print axioms XuGap.actualSelectedBorelOp_square
end XuGap
