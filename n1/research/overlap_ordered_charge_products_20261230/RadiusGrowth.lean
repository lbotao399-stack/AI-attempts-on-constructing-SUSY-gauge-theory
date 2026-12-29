import RadiusCost
import GraphRate

/-!
# Put the profile and polynomial growth into one moderate family
-/
noncomputable section
open Filter Real
namespace LocalCharge
variable {p : ℝ}

/-- The radius-dependent factor of the bound, including the logarithmic loss. -/
def profile (p C t : ℝ) : ℝ := t ^ C * Real.exp (C * ((p * Real.log t)^3 * t^(3*p/2)))

theorem scale_mono (hp : 2 ≤ p) {t u : ℝ} (ht : 0 ≤ t) (tu : t ≤ u) :
    scale p t ≤ scale p u :=
  Real.exp_le_exp.mpr (Real.rpow_le_rpow ht tu (by linarith))

theorem profile_bound (hp : 2 ≤ p) (C : ℝ) (hc : 0 ≤ C) :
    ∃ m : ℕ, ∀ t : ℝ, 1 ≤ t → profile p C t ≤ scale p t ^ m := by
  obtain ⟨m,hm⟩ := exists_nat_ge (C + C * p^3 * (12/p)^3)
  refine ⟨m,fun t ht => ?_⟩
  have t0 : 0 < t := by linarith
  have p0 : 0 < p := by linarith
  have b : 0 ≤ bill p t := (Real.rpow_pos_of_pos t0 _).le
  have l := mul_le_mul_of_nonneg_left (bill_log hp ht) hc
  have r := mul_le_mul_of_nonneg_left (envelope hp ht) (show 0 ≤ C*p^3 by positivity)
  unfold profile scale
  rw [Real.rpow_def_of_pos t0, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, mul_pow]
  linarith only [l,r,mul_le_mul_of_nonneg_right hm b]

#print axioms LocalCharge.profile
#print axioms LocalCharge.scale_mono
#print axioms LocalCharge.profile_bound
end LocalCharge
