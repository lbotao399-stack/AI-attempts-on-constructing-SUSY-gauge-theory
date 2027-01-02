import TargetThinVolume.Root

/-! For a fixed positive decay rate, even a fractional stretched exponential beats any prescribed power, with arbitrary fixed prefactor. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
def stretch (x : ℝ) := x ^ ((19 : ℝ) / 20)

theorem dominates (hc : 0 < c) (K b : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * x ^ b ≤ Real.exp (c * stretch x) := by
  have v : Tendsto stretch atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 20)
  have p := (tendsto_exp_mul_div_rpow_atTop (b * 20 / 19) c hc).comp v
  filter_upwards [p.eventually (eventually_ge_atTop K),eventually_ge_atTop (1 : ℝ)]
    with x h hx
  have t : 0 < x := zero_lt_one.trans_le hx
  have eq : stretch x ^ (b * 20 / 19) = x ^ b := by
    unfold stretch
    rw [← Real.rpow_mul t.le]
    ring_nf
  change K ≤ Real.exp (c * stretch x) / stretch x ^ (b * 20 / 19) at h
  rw [eq,le_div_iff₀ (Real.rpow_pos_of_pos t _)] at h
  exact h

theorem scalar_decay (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, x ^ 4 * Real.exp (-(c * stretch x)) ≤ x⁻¹ := by
  filter_upwards [dominates hc 1 5,eventually_ge_atTop (1 : ℝ)] with x h hx
  have t : 0 < x := zero_lt_one.trans_le hx
  norm_num at h
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  calc
    x ^ 4 = x⁻¹ * x ^ 5 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_pos.mpr t).le

end
end TargetThinGroups

#print axioms TargetThinGroups.stretch
#print axioms TargetThinGroups.dominates
#print axioms TargetThinGroups.scalar_decay
