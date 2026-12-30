import SoftRank.Quota
import Mathlib.Analysis.SpecificLimits.Basic

/-! Every fixed rank attained on half the vacuum mass excludes every bounded comparison. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.WardGram
variable {β m t : ℕ → ℝ} {n : ℕ → ℕ} [∀ i, NeZero (n i)]

def growing (β m t : ℕ → ℝ) (n : ℕ → ℕ) [∀ i, NeZero (n i)] : Prop :=
  ∀ k : ℕ, ∀ᶠ i in atTop, ready (β i) (m i) (t i) (n i) k

theorem large_quota (B : ℝ) : ∃ k : ℕ, B < quota k := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  obtain ⟨k,hk⟩ := (h.eventually (eventually_gt_atTop (2*B))).exists
  exact ⟨k,by unfold quota; linarith⟩

variable (h : growing β m t n)
include h

theorem growing.exceeds (B : ℝ) :
    ∀ᶠ i in atTop, ∀ p : ℕ, 0 < p →
      B * base (β i) (m i) (n i) < comparison (β i) (m i) p (t i) (n i) := by
  obtain ⟨k,hk⟩ := large_quota B
  filter_upwards [h k] with i hi
  intro p hp
  exact (mul_lt_mul_of_pos_right hk hi.2.2.2.1).trans_le (hi.cost hp)

theorem growing.diverges (p : ℕ → ℕ) (hp : ∀ i, 0 < p i) :
    Tendsto (fun i => comparison (β i) (m i) (p i) (t i) (n i) /
      base (β i) (m i) (n i)) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [h 0,h.exceeds B] with i hi e
  exact ((lt_div_iff₀ hi.2.2.2.1).mpr (e _ (hp i))).le

theorem growing.no_budget {r : ℕ} (hr : 0 < r) {D : ℝ} (hD : 0 ≤ D) :
    ∀ᶠ i in atTop, ∀ p : ℕ, 0 < p →
      ¬ PowerProfile (β i) (m i) p (t i) r (n i) D := by
  filter_upwards [h 0,h.exceeds (Real.exp (r*D/2))] with i hi e
  intro p hp hp'
  have hx := sharp_cost _ _ _ _ _ hp hi.2.2.1 hr hD hp'
  rw [reference_eq hp] at hx
  exact not_lt_of_ge hx (e _ hp)

theorem growing.no_source {r : ℕ} (hr : 0 < r) {C L : ℝ} (hc : 0 ≤ C) (hL : 0 ≤ L)
    (cells : ℕ) (side : ∀ᶠ i in atTop, ((n i : ℝ)*t i)^4 ≤ L*cells) :
    ∀ᶠ i in atTop, ¬ SlotSource (β i) (m i) (t i) r (n i) C := by
  filter_upwards [h 0,h.no_budget hr (by positivity : 0 ≤ 96*C*L*cells),side] with i hi e he
  exact fun hs => e 4 (by decide) (slot_profile _ _ _ r hi.2.2.1 hc cells he hs)

#print axioms SoftRank.growing
#print axioms SoftRank.large_quota
#print axioms SoftRank.growing.exceeds
#print axioms SoftRank.growing.diverges
#print axioms SoftRank.growing.no_budget
#print axioms SoftRank.growing.no_source

end SoftRank
end
