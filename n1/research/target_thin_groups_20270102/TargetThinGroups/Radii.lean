import TargetThinGroups.Finite

/-! Choose the spectator radius once. The thin radius then uses exactly the power 2C+1 of the source price. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
def spectator (B C : ℝ) := (8 * (1 + B*C + C^2))⁻¹

def radius (C P : ℝ) := P ^ (-(2*C+1))

theorem spectator_bounds (b : 0 ≤ B) (u : 1 ≤ C) :
    0 < spectator B C ∧ spectator B C ≤ 1/8 ∧ B*C*spectator B C ≤ 1/8 ∧
    2 * (C * spectator B C)^2 ≤ spectator B C := by
  have co := zero_le_one.trans u
  have bc := mul_nonneg b co
  have a : 0 < 8 * (1 + B*C + C^2) := by positivity
  have h : 0 < spectator B C := inv_pos.mpr a
  have eq : 8 * (1 + B*C + C^2) * spectator B C = 1 := mul_inv_cancel₀ a.ne'
  have e := mul_nonneg bc h.le
  have f := mul_nonneg (sq_nonneg C) h.le
  refine ⟨h,by linarith,by linarith,?_⟩
  have z : 2 * C^2 * spectator B C ≤ 1 := by linarith
  linarith [mul_le_mul_of_nonneg_right z h.le]

theorem radius_bounds (u : 1 ≤ C) (p : 8 ≤ P) :
    0 < radius C P ∧ radius C P ≤ 1/8 ∧ radius C P * P ^ (2*C+1) = 1 := by
  have b : 1 ≤ P := by linarith
  have j : 0 < P := zero_lt_one.trans_le b
  have h : 8 ≤ P^(2*C+1) := p.trans (Real.self_le_rpow_of_one_le b (by linarith))
  have z := Real.rpow_pos_of_pos j (2*C+1)
  rw [radius, Real.rpow_neg j.le]
  refine ⟨inv_pos.mpr z,?_,inv_mul_cancel₀ z.ne'⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

end
end TargetThinGroups

#print axioms TargetThinGroups.spectator
#print axioms TargetThinGroups.radius
#print axioms TargetThinGroups.spectator_bounds
#print axioms TargetThinGroups.radius_bounds
