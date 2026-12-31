import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Complex.Basic

/-! A usable separating-functional criterion for a complex closed
span. The same lemma applies to Schwartz space and to normed spaces. -/
noncomputable section
namespace ChargeLimit.Reconstruction
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E]

lemma closure_of_duals (S : Submodule ℂ E) {x : E}
    (h : ∀ f : E →L[ℂ] ℂ, (∀ y ∈ S, f y = 0) → f x = 0) :
    x ∈ closure (S : Set E) := by
  by_contra hx
  let M := S.topologicalClosure
  have hc : Convex ℝ (M : Set E) := (M.restrictScalars ℝ).convex
  obtain ⟨f,u,hf,hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜:=ℂ)
    hc S.isClosed_topologicalClosure hx
  have hz : ∀ y ∈ S, f y = 0 := by
    intro y hy
    by_contra hn
    have he := hf _ (M.smul_mem (f x / f y) (S.le_topologicalClosure hy))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn] at he
    exact (lt_irrefl _) (hu.trans he)
  have he := hf _ M.zero_mem
  rw [map_zero] at he
  rw [h _ hz] at hu
  exact (lt_irrefl _) (hu.trans he)

end ChargeLimit.Reconstruction
