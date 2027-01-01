import WeightTurn.Parts

/-! The truncations in the original one-map formula may be taken simultaneously, before any subsequence. They are nested in both orders. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap

def window (n : ℕ) : Module.End ℂ Label := ∑ j ∈ Finset.range (n+1), part j

theorem window_apply (n : ℕ) (V : Label) :
    window n V = ∑ j ∈ Finset.range (n+1), part j V := by
  simp [window,LinearMap.sum_apply]

theorem window_dim (n : ℕ) (V : Label) : window n V ∈ Label.dim n := by
  rw [window_apply]
  exact Submodule.sum_mem _ fun j hj =>
    dim_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (fixed j V)

theorem window_fixes {n : ℕ} {V : Label} (h : V ∈ Label.dim n) : window n V = V :=
  (window_apply _ _).trans (parts h)

theorem window_part (n j : ℕ) (V : Label) :
    window n (part j V) = if j ≤ n then part j V else 0 := by
  simp only [window_apply,part_part,Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff]

theorem nested (m n : ℕ) (V : Label) :
    window m (window n V) = window (min m n) V := by
  rcases le_total n m with h|h
  · rw [min_eq_right h]
    exact window_fixes (dim_mono h (window_dim _ _))
  rw [min_eq_left h, window_apply n, map_sum, window_apply m V]
  simp_rw [window_part]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  omega

theorem increment (n : ℕ) : window (n+1) - window n = part (n+1) := by
  unfold window
  rw [Finset.sum_range_succ,add_sub_cancel_left]

theorem grade_iff {n : ℕ} {V : Label} :
    V ∈ Label.dim n ↔ ∀ m, n < m → part m V = 0 := by
  refine ⟨fun h _ k => part_zero h k,fun h => ?_⟩
  obtain ⟨m,g⟩ := exists_dim V
  suffices a : window n V = V from a ▸ window_dim n V
  rw [←window_fixes g,window_apply m,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [window_part]
  split
  · rfl
  · next e => exact (h i (lt_of_not_ge e)).symm

end WeightTurn

#print axioms WeightTurn.window_apply
#print axioms WeightTurn.window_dim
#print axioms WeightTurn.window_fixes
#print axioms WeightTurn.window_part
#print axioms WeightTurn.nested
#print axioms WeightTurn.increment
#print axioms WeightTurn.grade_iff
