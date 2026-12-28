import BothTrials

/-!
# Separation of the unperturbed trials from the opposite lower bound
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Site Config Op)
variable {n : ℕ}

def trialDelay (B : ℝ) := (both_trials |B| (abs_nonneg _)).choose
def trialCost (B : ℝ) := (both_trials |B| (abs_nonneg _)).choose_spec.choose

theorem trial_cost_pos (B : ℝ) : 0 < trialCost B :=
  (both_trials |B| (abs_nonneg _)).choose_spec.choose_spec.1

def delay (B δ : ℝ) : ℝ :=
  max (trialDelay B : ℝ) (max (2*trialCost B) (12*trialCost B/δ))

theorem settled_trials [NeZero n] {B δ : ℝ} (hd : 0 < δ)
    (late : delay B δ < n) {M : Op n} {k : ℕ} (t : transported M k |B|) :
    finrank ℂ (trialPlus n) = 6 ∧ finrank ℂ (trialMinus n) = 2 ∧
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ 1/2 ∧ 2*η < δ/(6*n) ∧
      (∀ u ∈ trialPlus n, ‖onFields M u‖ ≤ η*‖u‖) ∧
      (∀ u ∈ trialMinus n, ‖u - onFields M u‖ ≤ η*‖u‖) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have pn : (0:ℝ) < n := by linarith
  obtain ⟨a,b⟩ := max_lt_iff.mp late
  obtain ⟨b,d⟩ := max_lt_iff.mp b
  have le : trialDelay B ≤ n := by exact_mod_cast a.le
  have h := (both_trials |B| (abs_nonneg _)).choose_spec.choose_spec.2 n le
  have pos := trial_cost_pos B
  refine ⟨h.1,h.2.1,trialCost B*(n:ℝ)⁻¹^2,by positivity,?_,?_,h.2.2 M k t⟩
  · rw [inv_pow,←div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  · rw [div_lt_iff₀ hd] at d
    rw [inv_pow,←div_eq_mul_inv]
    rw [←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_right d pn]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.trial_cost_pos
#print axioms XuGap.MagneticGrid.settled_trials
