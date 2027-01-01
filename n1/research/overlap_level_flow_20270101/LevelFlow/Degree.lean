import LevelFlow.Encode

/-! A fitted row automatically respects the native polynomial filtration. There is no norm estimate in this statement. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
namespace LevelFlow

variable {d : ℕ} {J : Label →ₗ[ℂ] Raw}

theorem emit_degree (h : WeightTurn.Lift J) {n : ℕ} {x : Rows Field Unit d}
    (u : Supported n x) (γ : List (Fin 4)) :
    emit J d x γ ∈ LatticeGap.polyDim (n - 2 * γ.length) := by
  rw [emit_at]
  apply Submodule.sum_mem
  intro i _
  split
  next e =>
    by_cases y : n < total i
    · rw [u i y,map_zero,map_zero]
      exact Submodule.zero_mem _
    have c : field i + 2 * (directions i).length ≤ n := by
      rw [directions,length_indices]
      simpa [total,order] using le_of_not_gt y
    apply LatticeDag.OneMap.polyDim_mono (m := field i) (by rw [e]; omega)
    exact h.filtered _ _ (homogeneous _ _).mem
  · exact Submodule.zero_mem _

theorem any_supported (x : Rows Field Unit d) : Supported d x :=
  fun i h => False.elim (not_lt.mpr (bound i) h)

theorem any_degree (h : WeightTurn.Lift J) (x : Rows Field Unit d) (γ : List (Fin 4)) :
    emit J d x γ ∈ LatticeGap.polyDim (d - 2 * γ.length) :=
  emit_degree h (any_supported x) γ

end LevelFlow

#print axioms LevelFlow.emit_degree
#print axioms LevelFlow.any_supported
#print axioms LevelFlow.any_degree
