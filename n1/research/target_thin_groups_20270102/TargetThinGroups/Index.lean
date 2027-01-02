import TargetThinGroups.Ratio

/-! A common starting level for the scale polynomials, scale ratios and inherited prices, from the actual exponents of the schedule. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology TargetThinQuotient
variable {x t u δ K C : ℝ} {X M : ℕ → ℝ} {q s : ℕ}
variable {L D c J B F P : ℝ} {L₀ J₀ p₀ g₀ h₀ Y : ℕ → ℝ} {l n : ℕ}
def slowRatio (X L₀ : ℕ → ℝ) : Prop :=
  ∃ A : ℝ, ∀ᶠ i in atTop,
    1 ≤ L₀ i ∧ Real.log (L₀ i) ≤ A * (1 + Real.log (Real.log (X i))) ^ ((1:ℝ)/10)

theorem ratio_tail (g : growth X M) (e : slowRatio X L₀) :
    ∀ᶠ i in atTop, 1 ≤ L₀ i ∧ L₀ i ≤ M i := by
  obtain ⟨A,p⟩ := e
  have t : Tendsto (fun i => 1 + Real.log (Real.log (X i))) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp g.1))
  filter_upwards [small_price g,p,t.eventually (eventually_ge_atTop 1),
    t.eventually (eventually_ge_atTop A)] with i h b r s
  have z : L₀ i ≤ slow 1 (X i) := by
    rw [slow, one_mul]
    exact ratio_price r s (zero_lt_one.trans_le b.1) b.2
  refine ⟨b.1,(z.trans h.2).trans ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le h.1
    (by norm_num : (1:ℝ)/40 ≤ 1)).trans_eq (Real.rpow_one _)

end
end TargetThinGroups

#print axioms TargetThinGroups.slowRatio
#print axioms TargetThinGroups.ratio_tail
