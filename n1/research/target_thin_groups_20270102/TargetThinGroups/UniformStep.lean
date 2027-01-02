import TargetThinGroups.Envelope

/-! The supremum is bounded even before the backward induction. This also handles Lean’s convention for a supremum over an unbounded family. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
open Finset
variable {L₀ J₀ : ℕ → ℝ}
theorem uniform_step (b : eligible D c K x) (hc : 0 < c) (hl : 1 ≤ L) (hr : L ≤ x)
    (j : J ≤ x ^ K) (u : 0 ≤ p) (a : 0 ≤ h)
    (s : step L D c J x p g h v) : step 1 D (c/2) 1 x p g h v := by
  have z : 0 ≤ expression 1 p g h := by unfold expression; positivity
  have d : BddAbove (Set.range (fun n : ℕ =>
      load 1 D (c/2) x n * expression 1 p g h)) := by
    refine ⟨expression 1 p g h, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact mul_le_of_le_one_left z (unit_load b.1 (half_pos hc) D n)
  intro guard
  apply (s guard).trans
  unfold multiple
  apply ciSup_le
  intro n
  exact (source_envelope b hc hl hr j u a n).trans (le_ciSup d n)

theorem uniform_increment (b : eligible D c K x) (hc : 0 < c) (hl : 1 ≤ L) (hr : L ≤ x)
    (j : J ≤ x ^ K) (u : 0 ≤ p) (a : 0 ≤ h) (hy : 1 ≤ y) (n : ℕ) :
    increment L D c J x y p g h n ≤ increment 1 D (c/2) 1 x y p g h n := by
  have v : 0 ≤ transport D y n := Real.rpow_nonneg (zero_le_one.trans hy) _
  unfold increment
  rw [mul_assoc (transport _ _ _),mul_assoc (transport _ _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (source_envelope b hc hl hr j u a n) v) (by positivity)

end
end TargetThinGroups

#print axioms TargetThinGroups.uniform_step
#print axioms TargetThinGroups.uniform_increment
