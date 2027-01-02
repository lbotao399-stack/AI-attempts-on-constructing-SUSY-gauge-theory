import TargetThinGroups.Entry

/-! Scalar terms at the fixed reading weight. The explicit bill retains the actual value of the recurrence inside each summand. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
open Finset
def increment (L D c J x y p g h : ℝ) (n : ℕ) :=
  x^4 * (transport D y n * load L D c x n * expression J p g h)

theorem increment_le (hl : 1 ≤ L) (hj : 0 ≤ J) (u : 0 ≤ p) (hy : 1 ≤ y)
    (s : η ≤ 1) (d : 0 ≤ η) (a : 0 ≤ h) (m : h ≤ η) (t : g^2 ≤ η) (n : ℕ) :
    increment L D c J x y p g h n ≤ η * bill L D c J x y p n := by
  have w : 0 ≤ transport D y n :=
    Real.rpow_nonneg (zero_le_one.trans hy) _
  have f := mul_nonneg w (load_pos (C := D) (c := c) (x := x) (n := n) hl).le
  unfold increment bill
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (nonlin hj u s d a m t) f)
    (show 0 ≤ x ^ 4 by positivity)).trans
  exact le_of_eq (by ring)

def drift (L D c J : ℝ) (X Y p₀ g₀ h₀ : ℕ → ℝ) (l n : ℕ) (S : ℕ → Finset ℕ) : ℝ :=
  ∑ i ∈ Ico l n, ∑ j ∈ S i, increment L D c J
    (X i) (Y i) (p₀ i) (g₀ (i+1)) (h₀ (i+1)) j

end
end TargetThinGroups

#print axioms TargetThinGroups.increment
#print axioms TargetThinGroups.increment_le
#print axioms TargetThinGroups.drift
