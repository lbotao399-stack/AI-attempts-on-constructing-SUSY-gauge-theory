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
One distinguished row can add one uncontrolled spatial direction.
A = norm with no such direction, B = sum of the one-direction
component norms. R is the observed separated norm, u the product
of escape constants. No angle between the extra direction and the
old subspace appears.
-/

variable {ι : Type*}

theorem sum_anchored (s : Finset ι) (b : ι → ℝ) (u A R ε : ℝ)
    (piece : ∀ i ∈ s, (u/2) * b i ≤ R + A + ε * ∑ j ∈ s, b j) :
    u * ∑ i ∈ s, b i ≤ 2 * s.card * (R + A + ε * ∑ i ∈ s, b i) := by
  have h := Finset.sum_le_sum piece
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  linarith

theorem absorb_one {A B R ε u d : ℝ} (hb : 0 ≤ B) (hr : 0 ≤ R)
    (he : 0 ≤ ε) (hd : 0 ≤ d) (lo : 0 ≤ u) (hi : u ≤ 1)
    (away : u * A ≤ R + ε * B)
    (anchored : u * B ≤ 2 * d * (R + A + ε * B))
    (tiny : 8 * d * ε ≤ u ^ 2) :
    u ^ 2 * (A + B) ≤ (2 + 8 * d) * R := by
  have sum : u * (R + A + ε * B) ≤ 2 * (R + ε * B) := by
    linarith [mul_le_mul_of_nonneg_right hi (add_nonneg hr (mul_nonneg he hb))]
  have first := mul_le_mul_of_nonneg_left anchored lo
  have second := mul_le_mul_of_nonneg_left sum hd
  have bound : u ^ 2 * B ≤ 8 * d * R := by
    linarith [mul_le_mul_of_nonneg_right tiny hb]
  rcases eq_or_lt_of_le hd with h | h
  · have aux : u ^ 2 * A ≤ 2 * R := by
      rw [← h] at anchored
      have small : u * B ≤ 0 := by simpa using anchored
      linarith [mul_le_mul_of_nonneg_left small he,
        mul_le_mul_of_nonneg_left away lo, mul_le_mul_of_nonneg_right hi hr]
    linarith
  · have err : ε * B ≤ R := by
      apply le_of_mul_le_mul_left _ (show 0 < 8*d by positivity)
      linarith [mul_le_mul_of_nonneg_right tiny hb]
    have base := mul_le_mul_of_nonneg_left away lo
    linarith [mul_le_mul_of_nonneg_right hi (add_nonneg hr (mul_nonneg he hb))]

theorem exceptional_bound (s : Finset ι) (b : ι → ℝ) {A R ε u T : ℝ}
    (hb : ∀ i ∈ s, 0 ≤ b i) (hr : 0 ≤ R)
    (he : 0 ≤ ε) (lo : 0 ≤ u) (hi : u ≤ 1)
    (away : u * A ≤ R + ε * ∑ i ∈ s, b i)
    (anchored : ∀ i ∈ s, (u/2) * b i ≤ R + A + ε * ∑ j ∈ s, b j)
    (tiny : 8 * (s.card : ℝ) * ε ≤ u ^ 2)
    (split : T ≤ A + ∑ i ∈ s, b i) :
    u ^ 2 * T ≤ (2 + 8 * s.card) * R := by
  exact (mul_le_mul_of_nonneg_left split (sq_nonneg u)).trans
    (absorb_one (Finset.sum_nonneg hb) hr he (by positivity) lo hi away
      (sum_anchored s b u A R ε anchored) tiny)

#print axioms Overlap.Moments.sum_anchored
#print axioms Overlap.Moments.absorb_one
#print axioms Overlap.Moments.exceptional_bound

end Overlap.Moments
