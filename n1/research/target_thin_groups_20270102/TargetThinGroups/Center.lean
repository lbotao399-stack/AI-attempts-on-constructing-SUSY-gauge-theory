import TargetThinGroups.Spacing

/-! Growth and displacement follow from the centered scale on the very same spacings. Only the growth of the auxiliary center enters this proof. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology TargetThinQuotient
variable {x t u δ K C : ℝ} {X M : ℕ → ℝ} {q s : ℕ}
variable {L D c J B F P : ℝ} {L₀ J₀ p₀ g₀ h₀ Y : ℕ → ℝ} {l n : ℕ}
open Finset
variable {b₀ b₁ b₂ u : ℝ}
def centered (X M : ℕ → ℝ) (x K : ℝ) : Prop :=
  ∀ i, X i = x + K * Real.log (M i)

theorem displacement (e : spaced M L₀) (b : centered X M x K) (i j : ℕ) :
    X i - X j = K * Real.log (M i / M j) := by
  have u := zero_lt_one.trans_le (spacing_bound e i).1
  have v := zero_lt_one.trans_le (spacing_bound e j).1
  rw [b i,b j,Real.log_div u.ne' v.ne']
  ring

theorem centered_growth (e : spaced M L₀) (b : centered X M x K)
    (hk : 0 < K) : growth X M := by
  have t := Real.tendsto_log_atTop.comp (spacing_large e)
  have g : Tendsto X atTop atTop := by
    have w : Tendsto (fun i => x + K * Real.log (M i)) atTop atTop :=
      tendsto_atTop_add_const_left _ x (t.const_mul_atTop hk)
    exact w.congr (fun i => (b i).symm)
  refine ⟨g,1 / (2*K),by positivity,?_⟩
  filter_upwards [g.eventually (eventually_ge_atTop (2*x))] with i h
  have m := zero_lt_one.trans_le (spacing_bound e i).1
  rw [← Real.le_log_iff_exp_le m,one_div,inv_mul_le_iff₀ (by positivity)]
  linarith [b i]

end
end TargetThinGroups

#print axioms TargetThinGroups.centered
#print axioms TargetThinGroups.displacement
#print axioms TargetThinGroups.centered_growth
