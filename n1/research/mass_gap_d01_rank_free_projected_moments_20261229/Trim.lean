import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Moments
set_option maxHeartbeats 1000000

/-!
An interior from one of the sixteen half-side shifts still sees
the low trace, even after removing the kernel and the old incidences
in each cell. Rank and losses are measured in complex coordinates.
-/

variable {ι : Type*}

theorem best_shift (s : Finset ι) (w : ι → ℝ)
    (card : s.card = 16) (M : ℝ) (lower : M ≤ ∑ i ∈ s, w i) :
    ∃ i ∈ s, M / 16 ≤ w i := by
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, large⟩ := Finset.exists_max_image s w hs
  refine ⟨i, hi, ?_⟩
  have upper : M ≤ ∑ _ ∈ s, w i := lower.trans (Finset.sum_le_sum large)
  rw [Finset.sum_const, card, nsmul_eq_mul] at upper
  norm_num at upper
  linarith

theorem remove_directions (s : Finset ι) (raw trim : ι → ℝ)
    (ν R k : ℝ) (kept : ν ^ 2 * R / 16 ≤ ∑ i ∈ s, raw i)
    (lost : ∀ i ∈ s, raw i ≤ trim i + k)
    (budget : (s.card : ℝ) * k ≤ ν ^ 2 * R / 32) :
    ν ^ 2 * R / 32 ≤ ∑ i ∈ s, trim i := by
  have add := Finset.sum_le_sum lost
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at add
  linarith

theorem mixed_trace (s : Finset ι) (weight d : ι → ℝ) (D : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ weight i) (heights : ∀ i ∈ s, D ^ 2 ≤ d i ^ 2) :
    D ^ 2 * ∑ i ∈ s, weight i ≤ ∑ i ∈ s, d i ^ 2 * weight i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_right (heights i hi) (pos i hi))

/-- R is the square of r. The first factor of ν comes from the
    retained input, the second from avoiding the old output sites. -/
theorem trimmed_signal {ν D r W S K : ℝ}
    (hK : 0 ≤ K) (seen : ν ^ 2 * r ^ 2 / 32 ≤ W)
    (mixed : D ^ 2 * W ≤ S) (seenOut : ν ^ 2 * S ≤ K ^ 2) :
    ν ^ 2 * D * r / 8 ≤ K := by
  have e := mul_le_mul_of_nonneg_left seen (sq_nonneg D)
  have f := (mul_le_mul_of_nonneg_left (e.trans mixed) (sq_nonneg ν)).trans seenOut
  have aux : (ν ^ 2 * D * r / 8) ^ 2 ≤ K ^ 2 := by
    have d : 0 ≤ (ν ^ 2 * D * r) ^ 2 := sq_nonneg _
    linarith
  by_contra! ht
  nlinarith

#print axioms Overlap.Moments.best_shift
#print axioms Overlap.Moments.remove_directions
#print axioms Overlap.Moments.mixed_trace
#print axioms Overlap.Moments.trimmed_signal

end Overlap.Moments
