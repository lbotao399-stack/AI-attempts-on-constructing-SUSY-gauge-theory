import Mathlib

/-! A telescoping estimate that does not assume the two steps commute. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]


theorem power_bound {P Q : A} {b : ℝ} (hb : 1 ≤ b) (hp : ‖P‖ ≤ b) (hq : ‖Q‖ ≤ b)
    (m : ℕ) : ‖P ^ m - Q ^ m‖ ≤ b ^ m * (m : ℝ) * ‖P - Q‖ := by
  have hn : 0 ≤ b := zero_le_one.trans hb
  induction m with
  | zero => simp
  | succ m ih =>
    have hu : ‖Q ^ m‖ ≤ b ^ m :=
      (norm_pow_le Q m).trans (pow_le_pow_left₀ (norm_nonneg _) hq m)
    have E : P ^ (m+1) - Q ^ (m+1) = (P - Q) * Q ^ m + P * (P ^ m - Q ^ m) := by
      rw [pow_succ',pow_succ',sub_mul,mul_sub]
      abel
    rw [E]
    calc
      _ ≤ ‖P - Q‖ * ‖Q ^ m‖ + ‖P‖ * ‖P ^ m - Q ^ m‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ‖P - Q‖ * (b ^ m * b) + b * (b ^ m * (m : ℝ) * ‖P - Q‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (hu.trans
          (le_mul_of_one_le_right (pow_nonneg hn m) hb)) (norm_nonneg _))
          (mul_le_mul hp ih (norm_nonneg _) hn)
      _ = _ := by push_cast; ring

#print axioms TwistedVacuum.power_bound

end TwistedVacuum
end
