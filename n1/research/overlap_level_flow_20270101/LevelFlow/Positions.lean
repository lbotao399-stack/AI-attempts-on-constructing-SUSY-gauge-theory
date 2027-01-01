import ReadingFit.Menu

/-! Diagonal restriction adds profile orders across the positions. All counts below are in doubled weights. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

abbrev Powers (ι : Type) := ι → Multi

variable {ι : Type} [Fintype ι]

def diag (α : Powers ι) : Multi := ∑ i, α i

def order (α : Powers ι) : ℕ := ∑ i, mass (α i)

theorem on_axis (α : Powers ι) (μ : Fin 4) : diag α μ = ∑ i, α i μ := by
  simp [diag, Finset.sum_apply]

theorem mass_diag (α : Powers ι) : mass (diag α) = order α := by
  unfold mass
  simp_rw [on_axis]
  rw [Finset.sum_comm]
  rfl

theorem order_zero : order (0 : Powers ι) = 0 := by simp [order,mass_zero]

theorem order_add (α γ : Powers ι) : order (α + γ) = order α + order γ := by
  simp [order,mass_add,Finset.sum_add_distrib]

theorem order_pos {α : Powers ι} (e : α ≠ 0) : 0 < order α := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  exact lt_of_lt_of_le (mass_pos hi)
    (Finset.single_le_sum (f := fun i => mass (α i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem vanished {α : Powers ι} (e : order α = 0) : α = 0 := by
  by_contra h
  exact (order_pos h).ne' e

theorem mass_delta {γ α : Powers ι} (h : γ ≤ α) :
    mass (diag (α - γ)) + order γ = order α := by
  rw [mass_diag,← order_add,tsub_add_cancel_of_le h]

end LevelFlow

#print axioms LevelFlow.on_axis
#print axioms LevelFlow.mass_diag
#print axioms LevelFlow.order_zero
#print axioms LevelFlow.order_add
#print axioms LevelFlow.order_pos
#print axioms LevelFlow.vanished
#print axioms LevelFlow.mass_delta
