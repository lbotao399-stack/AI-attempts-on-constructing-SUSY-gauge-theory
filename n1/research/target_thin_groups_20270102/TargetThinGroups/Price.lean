import TargetThinGroups.PerRoot

/-! The thin radius is exactly the reciprocal of a larger slow function. First fix the start, then take q large. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology Finset TargetThinQuotient
variable {L D c J B C P F b₀ b₁ b₂ : ℝ} {l q : ℕ} {M x₀ : ℕ → ℝ}
theorem tuned (C F u : ℝ) : radius C (slow F u) = (slow ((2*C+1)*F) u)⁻¹ := by
  unfold radius slow
  rw [Real.rpow_neg (Real.exp_pos _).le,← Real.exp_mul]
  congr 2
  ring

theorem eventually_eight (g : growth x₀ M) (a : 0 < F) :
    ∀ᶠ q in atTop, 8 ≤ slow F (x₀ q) := by
  have t := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp g.1)
  have u : Tendsto (fun q => 1 + Real.log (Real.log (x₀ q))) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) t
  have v := (tendsto_pow_atTop (α := ℝ) (n := 3) (by decide)).comp u
  exact (Real.tendsto_exp_atTop.comp (v.const_mul_atTop a)).eventually (eventually_ge_atTop 8)

theorem enough (g : growth x₀ M) (hl : 1 ≤ L) (hd : 0 ≤ D) (hc : 0 < c)
    (hj : 0 ≤ J) (B : ℝ) : ∀ᶠ l in atTop, ∀ i ≥ l, prepared L D c J B (M i) := by
  obtain ⟨s,t⟩ := eventually_atTop.1 ((growth_large g).eventually
    (eventually_prepared hl hd hc hj B))
  filter_upwards [eventually_ge_atTop s] with l h i e using t i (h.trans e)

end
end TargetThinGroups

#print axioms TargetThinGroups.tuned
#print axioms TargetThinGroups.eventually_eight
#print axioms TargetThinGroups.enough
