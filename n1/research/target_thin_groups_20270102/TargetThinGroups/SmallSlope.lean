import TargetThinGroups.LogPrice

/-! The derivative bound is uniform in both endpoints, even for a second endpoint arbitrarily far out on the same half-line. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology TargetThinQuotient
variable {x t u δ K C : ℝ} {X M : ℕ → ℝ} {q s : ℕ}
theorem eventually_slope (d : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, HasDerivAt logPrice (slope x) x ∧ ‖slope x‖ ≤ δ := by
  have h := (tendsto_exp_mul_div_rpow_atTop 1 1 zero_lt_one).comp Real.tendsto_log_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (3 / δ)),eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x e hx hl
  change 3 / δ ≤ Real.exp (1 * Real.log x) / Real.log x ^ (1:ℝ) at e
  rw [one_mul,Real.exp_log hx, Real.rpow_one,div_le_div_iff₀ d (zero_lt_one.trans_le hl)] at e
  refine ⟨price_derivative hx hl,(slope_le hx hl).trans ?_⟩
  rwa [div_le_iff₀ hx, mul_comm δ]

theorem price_increase (d : 0 < δ) :
    ∀ᶠ t : ℝ in atTop, ∀ x ≥ t, logPrice x - logPrice t ≤ δ * (x-t) := by
  obtain ⟨u,h⟩ := eventually_atTop.mp (eventually_slope d)
  filter_upwards [eventually_ge_atTop u] with t ht x hx
  have a := (convex_Ici u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (h y hy).1.hasDerivWithinAt) (fun y hy => (h y hy).2)
    (show t ∈ Set.Ici u from ht) (show x ∈ Set.Ici u from ht.trans hx)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx)] at a
  exact (le_abs_self _).trans a

end
end TargetThinGroups

#print axioms TargetThinGroups.eventually_slope
#print axioms TargetThinGroups.price_increase
