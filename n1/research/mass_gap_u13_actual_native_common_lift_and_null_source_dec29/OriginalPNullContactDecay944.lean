import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! Functional §4 Eq.(7): actual nonzero-separation external equation
hits have exp(−c/a_N) tail, while original whole-line moments and
bounded null-row coefficients cost fixed powers of a_N⁻¹. -/
namespace XuGap
open Filter Topology
noncomputable section

theorem originalPNullContactDecay944 (a:ℕ→ℝ) (ha:∀ n,0<a n)
    (hlim:Tendsto a atTop (𝓝 0)) (C p c:ℝ) (hc:0<c):
    Tendsto (fun n=>C*((a n)⁻¹)^p*Real.exp (-c*(a n)⁻¹)) atTop (𝓝 0):=by
  have hinv:Tendsto (fun n=>(a n)⁻¹) atTop atTop:=by
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall (fun n=>ha n)⟩)
  have ht:=((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc).comp hinv).const_mul C
  simpa [Function.comp_def,mul_assoc] using ht

theorem originalPNullContactRead944 (a:ℕ→ℝ) (ha:∀ n,0<a n)
    (hlim:Tendsto a atTop (𝓝 0)) (C p c:ℝ) (hc:0<c)
    (g:ℕ→ℂ) (hbound:∀ᶠ n in atTop,‖g n‖≤C*((a n)⁻¹)^p*Real.exp (-c*(a n)⁻¹)):
    Tendsto g atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun n=>norm_nonneg _) hbound
    (originalPNullContactDecay944 a ha hlim C p c hc)

#print axioms originalPNullContactDecay944
#print axioms originalPNullContactRead944
end
end XuGap
