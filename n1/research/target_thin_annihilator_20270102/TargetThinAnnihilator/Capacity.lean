import TargetThinAnnihilator.Available

/-! At most half the number of still available generators can be supplied by the quadratic perturbation. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable (f : Grass n →ₗ[ℂ] ℂ)
omit [Fintype n] in
theorem spent_card {s : Finset n} {i j : n} (hi : i ∈ s) (hj : j ∈ s.erase i) :
    ((s.erase i).erase j).card + 2 = s.card := by
  have h := Finset.card_erase_add_one hj
  have h' := Finset.card_erase_add_one hi
  omega

theorem above {M : Matrix n n ℂ} {s : Finset n} {P : List n}
    (h : available M s P) {k : ℕ} (hk : s.card < 2*k) :
    layer f M P k = 0 := by
  induction k generalizing s P with
  | zero => omega
  | succ k ih =>
    rw [remaining f h]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have := spent_card hi hj
    rw [ih (available_next h i j) (by omega), mul_zero]

theorem local_series {M : Matrix n n ℂ} {s : Finset n} (h : available M s []) :
    f (gaussianOn M) =
    ∑ k ∈ Finset.range (s.card / 2 + 1), (k.factorial : ℂ)⁻¹ * layer f M [] k := by
  have hsm := Finset.card_le_univ s
  have hsum : f (gaussianOn M) =
      ∑ k ∈ Finset.range (Fintype.card n + 1), (k.factorial : ℂ)⁻¹ * layer f M [] k := by
    simp [gaussianOn, layer, word, map_sum]
  rw [hsum]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hk
  rw [Finset.mem_range] at hk
  rw [above f h (by omega : s.card < 2 * k), mul_zero]

theorem local_difference {M : Matrix n n ℂ} {s : Finset n} (h : available M s []) :
    f (gaussianOn M) - f 1 =
    ∑ k ∈ Finset.range (s.card / 2), ((k+1).factorial : ℂ)⁻¹ * layer f M [] (k+1) := by
  rw [local_series f h, Finset.sum_range_succ', layer_zero]
  simp [word]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.spent_card
#print axioms TargetThinAnnihilator.above
#print axioms TargetThinAnnihilator.local_series
#print axioms TargetThinAnnihilator.local_difference
