import TargetUniformOrder.Orders

/-! A one-order buffer gives a global Lipschitz bound on each observed derivative. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open scoped NNReal
theorem jet_control {s : Orders} (i : s) {f : TestSpace X}
    (h : gauge (extra s) f ≤ 1) :
    (∀ x, ‖iteratedFDeriv ℝ i.val.2 f x‖ ≤ 1) ∧
    LipschitzWith 1 (iteratedFDeriv ℝ i.val.2 f) := by
  have h₀ : (0,i.val.2) ∈ extra s :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.property))
  have h₁ : (0,i.val.2 + 1) ∈ extra s :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.property))
  refine ⟨fun x => (derivative_bound h₀ f x).trans h,?_⟩
  refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    ((f.smooth (i.val.2 + 1)).differentiable_iteratedFDeriv (m := i.val.2) (by exact_mod_cast Nat.lt_succ_self _)) fun x => ?_
  change ‖fderiv ℝ (iteratedFDeriv ℝ i.val.2 f) x‖ ≤ (1:ℝ)
  rw [norm_fderiv_iteratedFDeriv]
  exact (derivative_bound h₁ f x).trans h

abbrev Values (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) :=
  X [×n]→L[ℝ] ℂ

theorem jet_proper [FiniteDimensional ℝ X] (n : ℕ) : ProperSpace (Values X n) := by
  letI : FiniteDimensional ℝ (Values X n) :=
    FiniteDimensional.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear :
        Values X n →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => X) ℂ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  exact FiniteDimensional.proper_real _

end
end TargetReconstruction.UniformOrder
