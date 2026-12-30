import TwistedVacuum.Power

/-! A common bound for small steps whose rescaled increments converge. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]


def speed (P : ℕ → A) (n : ℕ) : A := (n : ℝ) • (P n - 1)

omit [CompleteSpace A] in
theorem eventual_bound {P : ℕ → A} {B : A} (h : Tendsto (speed P) atTop (𝓝 B)) :
    ∀ᶠ n in atTop, ‖P n‖ ≤ Real.exp ((‖B‖ + 1) / (n : ℝ)) := by
  filter_upwards [h.norm.eventually (gt_mem_nhds (lt_add_one ‖B‖)),
    eventually_gt_atTop (0 : ℕ)] with n hn hp
  have hp' : (0 : ℝ) < n := by exact_mod_cast hp
  simp only [speed,norm_smul,Real.norm_of_nonneg hp'.le] at hn
  have h₁ : ‖P n - 1‖ ≤ (‖B‖ + 1) / (n : ℝ) := (le_div_iff₀ hp').mpr (by rw [mul_comm]; exact hn.le)
  apply le_trans _ (Real.add_one_le_exp _)
  calc
    ‖P n‖ = ‖P n - 1 + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖P n - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; exact add_le_add h₁ le_rfl

#print axioms TwistedVacuum.speed
#print axioms TwistedVacuum.eventual_bound

end TwistedVacuum
end
