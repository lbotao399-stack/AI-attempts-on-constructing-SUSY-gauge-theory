import TargetThinGroups.LogRatio

/-! Both price bounds from a single logarithmic coupling schedule. There is no choice of a starting level after seeing the cutoff or the test. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology TargetThinQuotient
variable {x t u δ K C : ℝ} {X M : ℕ → ℝ} {q s : ℕ}
def controls (X M : ℕ → ℝ) (j : ℕ) : Prop :=
  (∀ i ≥ j, 1 ≤ M i ∧ slow 1 (X i) ≤ M i ^ ((1:ℝ)/40)) ∧
  ∀ q ≥ j, ∀ i ≥ j, slow 1 (X i) ≤ slow 1 (X q) * rise (M i) (M q)

theorem small_price (g : growth X M) :
    ∀ᶠ i in atTop, 1 ≤ M i ∧ slow 1 (X i) ≤ M i ^ ((1:ℝ)/40) := by
  filter_upwards [power g (C := 1) zero_le_one (η := 1/40) (by norm_num)] with i h
  exact ⟨h.1, (le_self_pow₀ h.2.1 (by decide : 3 ≠ 0)).trans h.2.2⟩

theorem control (g : growth X M) (hk : 0 < K)
    (line : ∀ᶠ q in atTop, ∀ i ≥ q, X i - X q = K * Real.log (M i / M q)) :
    ∀ᶠ j in atTop, controls X M j := by
  obtain ⟨u,f⟩ := eventually_atTop.1 ((small_price g).and
    ((g.1.eventually (eventually_gt_atTop 0)).and
      (((Real.tendsto_log_atTop.comp g.1).eventually (eventually_ge_atTop 1)).and
        (((g.1.eventually (price_bound (δ := 1/4) (by norm_num) hk))).and line))))
  filter_upwards [eventually_ge_atTop u] with j h
  refine ⟨fun i hi => (f i (h.trans hi)).1, ?_⟩
  intro q hq i hi
  obtain ⟨⟨p,_⟩,x,r,_,xline⟩ := f i (h.trans hi)
  obtain ⟨⟨z,_⟩,_,_,b,yline⟩ := f q (h.trans hq)
  have m := zero_lt_one.trans_le p
  have n := zero_lt_one.trans_le z
  apply price_across x r m n b
  rcases le_total q i with d|d
  · exact yline i d
  · rw [← neg_sub, xline q d, Real.log_div m.ne' n.ne', Real.log_div n.ne' m.ne']
    ring

end
end TargetThinGroups

#print axioms TargetThinGroups.controls
#print axioms TargetThinGroups.small_price
#print axioms TargetThinGroups.control
