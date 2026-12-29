import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Spatial
set_option maxHeartbeats 1000000

open Finset

variable {ι : Type*}

/-- Pay all outside pairings out of the unused factors of the measured
minor and still gain g powers of the lowest selected inverse. -/
theorem spare_factors [DecidableEq ι] (s t : Finset ι) (st : t ⊆ s) (z : ι → ℝ)
    (D : ℝ) (big : 1 ≤ D) (floor : ∀ i ∈ s, D ≤ z i)
    (l g : ℕ) (room : t.card + l + g ≤ s.card) :
    (∏ i ∈ t, z i) * D^l * D^g ≤ ∏ i ∈ s, z i := by
  have dp : 0 ≤ D := by linarith
  have hn : 0 ≤ ∏ i ∈ t, z i := prod_nonneg fun i hi => dp.trans (floor i (st hi))
  have card : l + g ≤ (s \ t).card := by rw [card_sdiff st]; omega
  calc
    _ = D^(l+g) * ∏ i ∈ t, z i := by rw [pow_add]; ring
    _ ≤ (∏ _i ∈ s \ t, D) * ∏ i ∈ t, z i := by
      rw [prod_const]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ big card) hn
    _ ≤ (∏ i ∈ s \ t, z i) * ∏ i ∈ t, z i :=
      mul_le_mul_of_nonneg_right
        (prod_le_prod (fun _ _ => dp) (fun i hi => floor i (mem_sdiff.mp hi).1)) hn
    _ = _ := prod_sdiff st

/-- Complex slots cost at most one singular factor per matched pair.
Each selected quaternionic row pays for two factors. -/
theorem count_gain (b j l : ℕ) (slots : 2*(j+l) ≤ b) :
    0 < 2*(b/4+1) - b/2 ∧
      j + l + (2*(b/4+1) - b/2) ≤ 2*(b/4+1) := by omega

theorem selected_price [DecidableEq ι] (s t : Finset ι) (st : t ⊆ s) (z : ι → ℝ)
    (D : ℝ) (big : 1 ≤ D) (floor : ∀ i ∈ s, D ≤ z i)
    (l b : ℕ) (pairs : 2*(t.card+l) ≤ b) (rank : s.card = 2*(b/4+1)) :
    (∏ i ∈ t, z i) * D^l ≤ (∏ i ∈ s, z i) / D^(2*(b/4+1)-b/2) := by
  have dp : 0 < D := by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  exact spare_factors s t st z D big floor l _ (by rw [rank]; exact (count_gain _ _ _ pairs).2)

#print axioms Overlap.Spatial.spare_factors
#print axioms Overlap.Spatial.count_gain
#print axioms Overlap.Spatial.selected_price

end Overlap.Spatial
