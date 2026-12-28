import Mathlib.Analysis.InnerProductSpace.Projection
noncomputable section
open Topology Filter
open scoped InnerProductSpace
namespace XuGap
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [AddCommGroup V] [Module ℂ V]
-- Vectorwise density is sufficient for the actual contradiction: no Hahn-Banach on an operator-norm range.
theorem actualVectorApprox_ofScalarUniqueness (F : V →ₗ[ℂ] H) (L N : Submodule ℂ V)
    (hNull : ∀ a ∈ N, F a=0)
    (hUCP : ∀ y : H, (∀ a ∈ L, ⟪y,F a⟫_ℂ=0) → (∀ a ∈ N, ⟪y,F a⟫_ℂ=0) →
      ∀ a : V, ⟪y,F a⟫_ℂ=0)
    (g : V) (ε : ℝ) (he : 0 < ε) :
    ∃ f : V, f ∈ L ∧ ‖F g-F f‖<ε ∧ ‖F f‖≤‖F g‖+ε := by
  let M := L.map F
  have hm : F g ∈ M.topologicalClosure := by
    rw [← M.orthogonal_orthogonal_eq_closure]
    apply (Submodule.mem_orthogonal _ _).2
    intro y hy
    have h1 : ∀ a ∈ L, ⟪y,F a⟫_ℂ=0 := by
      intro a ha
      exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).1 hy (F a) ⟨a,ha,rfl⟩)
    have h2 : ∀ a ∈ N, ⟪y,F a⟫_ℂ=0 := by
      intro a ha
      rw [hNull a ha,inner_zero_right]
    exact hUCP y h1 h2 g
  change F g ∈ closure (M:Set H) at hm
  obtain ⟨z,hz,hclose⟩ := Metric.mem_closure_iff.1 hm ε he
  obtain ⟨f,hf,rfl⟩ := hz
  have hh : ‖F g-F f‖<ε := by simpa [dist_eq_norm,dist_comm] using hclose
  refine ⟨f,hf,hh,?_⟩
  calc
    ‖F f‖ ≤ ‖F g‖+‖F g-F f‖ := by
      rw [norm_sub_rev]
      calc
        _ = ‖F g+(F f-F g)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    _ ≤ ‖F g‖+ε := add_le_add_left hh.le _
#print axioms XuGap.actualVectorApprox_ofScalarUniqueness
end XuGap
