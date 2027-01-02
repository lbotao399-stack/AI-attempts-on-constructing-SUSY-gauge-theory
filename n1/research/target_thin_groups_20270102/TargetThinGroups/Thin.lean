import TargetThinGroups.Scales

/-! The same choice of rho controls both the price of a single thin group and the unpriced square that appears in the induction. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
def thin (C ρ P y t : ℝ) := ρ * P^C * fall y t

theorem thin_bounds {t p ρ P : ℝ} (hx : 0 < x) (h : x ≤ y) (ht : 0 < t)
    (hP : 8 ≤ P) (hC : 1 ≤ C) (hr : 0 ≤ ρ)
    (budget : ρ * P ^ (2*C+1) ≤ 1) (hp : p ≤ P * rise x t) :
    p * thin C ρ P y t ≤ 1/8 ∧ 2 * thin C ρ P y t ^ 2 ≤ ρ := by
  have u : 1 ≤ P := by linarith
  have v : 0 < P := zero_lt_one.trans_le u
  have v' : 0 < P ^ C := Real.rpow_pos_of_pos v _
  have a := fall_in (hx.trans_le h) ht
  have f : ρ * P^C * fall y t ≤ ρ * P^C :=
    mul_le_of_le_one_right (by positivity) a.2
  unfold thin
  rw [Real.rpow_add v, Real.rpow_one, two_mul, Real.rpow_add v] at budget
  constructor
  · calc
      _ ≤ P * rise x t * (ρ * P^C * fall y t) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg (by positivity) a.1.le)
      _ = ρ * P^C * P * (rise x t * fall y t) := by ring
      _ ≤ ρ * P^C * P := mul_le_of_le_one_right (by positivity) (rise_fall hx h ht)
      _ ≤ 1/8 := by
        have b : 8 ≤ P^C := hP.trans (Real.self_le_rpow_of_one_le u hC)
        have g := mul_le_mul_of_nonneg_left b (show 0 ≤ ρ * P^C * P by positivity)
        linarith
  · have m : ρ * (P ^ C * P ^ C) * 2 ≤ 1 := by
      rw [← mul_assoc] at budget
      exact (mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ P) (by positivity)).trans budget
    have g := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ ρ * P^C by positivity) a.1.le) f 2
    linarith [mul_le_mul_of_nonneg_left m hr]

end
end TargetThinGroups

#print axioms TargetThinGroups.thin
#print axioms TargetThinGroups.thin_bounds
