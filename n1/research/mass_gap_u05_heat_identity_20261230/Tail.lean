import ThermalWords.Filling

/-! Scalar tail of the smoothed sign. The threshold one half comes from the proved admitted Wilson gap. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators

def response (u x : ℝ) := 2 * share u x - 1

theorem share_bounds (u x : ℝ) : 0 ≤ share u x ∧ share u x ≤ 1 := by
  unfold share
  exact ⟨by positivity, (div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one)⟩

theorem response_bound (u x : ℝ) : |response u x| ≤ 1 := by
  obtain ⟨a,b⟩ := share_bounds u x
  unfold response
  rw [abs_le]
  constructor <;> linarith

theorem share_low {u x : ℝ} (hu : 0 ≤ u) (hx : x ≤ -1/2) : share u x ≤ Real.exp (-u) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (show 2*u*x ≤ -u by nlinarith))
  exact div_le_self (Real.exp_pos _).le (le_add_of_nonneg_left (Real.exp_pos _).le)

theorem share_high {u x : ℝ} (hu : 0 ≤ u) (hx : 1/2 ≤ x) : 1 - share u x ≤ Real.exp (-u) := by
  have g : 1 - share u x = 1/(Real.exp (2*u*x) + 1) := by
    unfold share
    field_simp
  rw [g]
  refine le_trans ?_ (Real.exp_le_exp.mpr (show -(2*u*x) ≤ -u by nlinarith))
  rw [Real.exp_neg,one_div]
  exact (inv_le_inv₀ (by positivity) (Real.exp_pos _)).2 (le_add_of_nonneg_right zero_le_one)

theorem response_tail {u x : ℝ} (hu : 0 ≤ u) (hx : 1/4 ≤ x^2) :
    |response u x - (if 0 < x then 1 else -1)| ≤ 2 * Real.exp (-u) := by
  obtain ⟨a,b⟩ := share_bounds u x
  unfold response
  split
  · have q := share_high hu (show 1/2 ≤ x by nlinarith)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have q := share_low hu (show x ≤ -1/2 by nlinarith)
    rw [abs_of_nonneg (by linarith)]
    linarith

#print axioms ThermalWords.response
#print axioms ThermalWords.share_bounds
#print axioms ThermalWords.response_bound
#print axioms ThermalWords.share_low
#print axioms ThermalWords.share_high
#print axioms ThermalWords.response_tail

end ThermalWords
end
