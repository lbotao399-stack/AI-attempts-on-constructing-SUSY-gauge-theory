import XuGap.ActualCommonRNSpectralSelectedBorelVector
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
include hMR hSR in
theorem actualSelectedBorelVector_cost (v:K) (f:FourMomentum→ℂ) (hf:BoundedSymbol f)
    (C:ℝ) (hC0:∀ q,‖f q‖≤C):
    ‖actualSelectedBorelVector S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf‖≤C*‖v‖:=by
  let μ:=actualSelectedCompactMeasure S B R hMem hA hAR hC hCR hM hMR hS hSR v
  letI:IsFiniteMeasure μ:=⟨by rw [show μ univ=ENNReal.ofReal (‖v‖^2) from hMass v]; exact ENNReal.ofReal_lt_top⟩
  let m:=actualSelectedBoundedMemLp S B R hMem hA hAR hC hCR hM hMR hS hSR hMass v f hf
  have hCpos:0≤C:=(norm_nonneg (f 0)).trans (hC0 0)
  have hi:Integrable (fun q=>‖f q‖^2) μ:=(memLp_two_iff_integrable_sq_norm m.1).mp m
  have hineq: (∫ q,‖f q‖^2 ∂μ)≤C^2*‖v‖^2:=by
    calc
      _≤∫ _ :FourMomentum,C^2 ∂μ:=integral_mono hi (integrable_const _) (fun q=>pow_le_pow_left₀ (norm_nonneg _) (hC0 q) _)
      _=_:=by
        rw [integral_const,Measure.real,show μ univ=ENNReal.ofReal (‖v‖^2) from hMass v,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCpos (norm_nonneg _))).mp
  rw [actualSelectedBorelVector_square S B R hMem hA hAR hC hCR hM hMR hS hSR hMass,mul_pow]
  exact hineq
#print axioms XuGap.actualSelectedBorelVector_cost
end XuGap
