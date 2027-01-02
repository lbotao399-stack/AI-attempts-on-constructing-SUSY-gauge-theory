import TargetThinGroups.Schedule

/-! Transport the scalar charge back to the fixed level. The remaining multiplicity factor is geometric even after paying for a full step and its nonlinear coefficient. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
def transport (D y : ℝ) (n : ℕ) := y ^ (D * ((n:ℝ)+2))

theorem scalar_weight (hx : late L D c J B x)
    (h : 1 ≤ L) (d : 0 ≤ D) (hj : 0 ≤ J) (hp : 0 ≤ p)
    (a : L ^ (2*D) ≤ Real.exp (c/2 * stretch x))
    (rj : reserve J p ≤ Real.exp (c/2 * stretch x))
    (s : 1 ≤ y) (t : y ≤ x) (n : ℕ) :
    transport D y n * load L D c x n * reserve J p ≤
      screen (c/2) x * (screen c x)^n := by
  have q := hx.2.2.2.1 y s t n
  have f := groups h d a n
  have eq : 0 ≤ L ^ (D * ((n:ℝ)+2)) := Real.rpow_nonneg (zero_le_one.trans h) _
  have hz := Real.exp_pos (-2*c*(n+1)*stretch x)
  unfold transport load screen
  have v := mul_le_mul q (mul_le_mul_of_nonneg_right f hz.le)
    (mul_nonneg eq hz.le) (Real.exp_pos _).le
  refine (mul_le_mul v rj (reserve_pos hj hp).le
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hz.le))).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp]
  linarith

end
end TargetThinGroups

#print axioms TargetThinGroups.transport
#print axioms TargetThinGroups.scalar_weight
