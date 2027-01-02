import TargetThinGroups.Center

/-! On the scheduled lattice the change of scalar weight has Y i = M i / M l. The first and last allowed values cause no endpoint loss. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology TargetThinQuotient
variable {x t u δ K C : ℝ} {X M : ℕ → ℝ} {q s : ℕ}
variable {L D c J B F P : ℝ} {L₀ J₀ p₀ g₀ h₀ Y : ℕ → ℝ} {l n : ℕ}
open Finset
variable {b₀ b₁ b₂ u : ℝ}
def regular (X M L₀ : ℕ → ℝ) (l : ℕ) : Prop :=
  controls X M l ∧ ∀ i ≥ l, 1 ≤ L₀ i ∧ L₀ i ≤ M i

theorem regular_tail (e : spaced M L₀) (b : centered X M x K)
    (hk : 0 < K) (h : slowRatio X L₀) :
    ∀ᶠ l in atTop, regular X M L₀ l := by
  have g := centered_growth e b hk
  obtain ⟨j,d⟩ := eventually_atTop.mp (ratio_tail g h)
  have y : ∀ᶠ q in atTop, ∀ i ≥ q, X i - X q = K * Real.log (M i / M q) :=
    .of_forall fun q i _ => displacement e b i q
  filter_upwards [control g hk y, eventually_ge_atTop j] with l p hl
  exact ⟨p,fun i hi => d i (hl.trans hi)⟩

theorem relative (e : spaced M L₀) (l n : ℕ) (i : ℕ) (h : i ∈ Ico l n) :
    1 ≤ M i / M l ∧ M i / M l ≤ M i := by
  have d := (spacing_bound e l).1
  exact ⟨(one_le_div (zero_lt_one.trans_le d)).2
    (spacing_mono e (mem_Ico.mp h).1),
    div_le_self (zero_le_one.trans (spacing_bound e i).1) d⟩

end
end TargetThinGroups

#print axioms TargetThinGroups.regular
#print axioms TargetThinGroups.regular_tail
#print axioms TargetThinGroups.relative
