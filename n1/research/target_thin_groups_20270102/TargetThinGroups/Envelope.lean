import TargetThinGroups.Absorb

/-! A uniform upper bound on each term of the varying-ratio recurrence. A different ratio and inherited price are allowed at every level. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
open Finset
variable {L₀ J₀ : ℕ → ℝ}
theorem source_envelope (b : eligible D c K x) (hc : 0 < c) (hl : 1 ≤ L) (hr : L ≤ x)
    (j : J ≤ x ^ K) (u : 0 ≤ p) (a : 0 ≤ h) (n : ℕ) :
    load L D c x n * expression J p g h ≤
    load 1 D (c/2) x n * expression 1 p g h := by
  have hx := zero_le_one.trans (stretch_one b.1)
  have e : 1 ≤ Real.exp (c/2 * stretch x) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have v : J ≤ Real.exp (c/2 * stretch x) := j.trans b.2.1
  have z : 0 ≤ expression 1 p g h := by unfold expression; positivity
  have d : expression J p g h ≤ Real.exp (c/2 * stretch x) * expression 1 p g h := by
    unfold expression
    rw [mul_add (Real.exp _),one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right v a)
      (le_mul_of_one_le_left (by positivity) e)
  exact (mul_le_mul_of_nonneg_left d (load_pos hl).le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (absorb b hc hl hr n) z)

theorem unit_load (hx : 1 ≤ x) (hc : 0 < c) (D : ℝ) (n : ℕ) : load 1 D c x n ≤ 1 := by
  have hz := zero_le_one.trans (stretch_one hx)
  rw [load, Real.one_rpow, one_mul, Real.exp_le_one_iff]
  linarith [mul_nonneg (mul_nonneg hc.le (add_nonneg
    (Nat.cast_nonneg (α := ℝ) n) zero_le_one)) hz]

end
end TargetThinGroups

#print axioms TargetThinGroups.source_envelope
#print axioms TargetThinGroups.unit_load
