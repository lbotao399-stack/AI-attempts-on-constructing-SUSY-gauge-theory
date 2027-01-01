import WeightTurn.Finite
import LatticeDag.OneMap

/-! A constant polynomial meets the trajectory estimate at every cutoff. Only boundedness from above is used, including the initial lattices. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

theorem letter_bound {P : Raw} {n : ℕ} (h : P ∈ rawDim n) (l : List Factor)
    (e : coeff l P ≠ 0) : wordWeight l ≤ n := by
  by_contra! u
  have a := pick (wordWeight l) l P
  rw [above h u,map_zero,if_pos rfl] at a
  exact e a.symm

theorem price (tr : Trajectory) {P : Raw} {n : ℕ} (h : P ∈ polyDim n)
    (l : List Factor) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ N,
      ‖coeff l P‖ ≤ C * tr.a N ^ (-ε - ((n:ℝ) - wordWeight l) / 2) := by
  by_cases e : coeff l P = 0
  · exact ⟨0,fun _ => by simp [e]⟩
  obtain ⟨B,hB⟩ := tr.a_lim.bddAbove_range
  have hl : (wordWeight l:ℝ) ≤ n := by exact_mod_cast letter_bound h.1 l e
  let p : ℝ := ε + ((n:ℝ) - wordWeight l) / 2
  have hp : 0 ≤ p := by unfold p; linarith
  refine ⟨‖coeff l P‖ * B^p,fun N => ?_⟩
  have ha := tr.a_pos N
  rw [show -ε - ((n:ℝ) - wordWeight l) / 2 = -p by unfold p; ring,
    Real.rpow_neg ha.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos ha p)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ha.le (hB (Set.mem_range_self N)) hp) (norm_nonneg _)

end WeightTurn

#print axioms WeightTurn.letter_bound
#print axioms WeightTurn.price
