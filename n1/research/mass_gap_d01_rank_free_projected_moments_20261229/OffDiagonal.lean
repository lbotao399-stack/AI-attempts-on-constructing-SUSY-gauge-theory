import Blocks
import Trim

noncomputable section
namespace Overlap.Moments
set_option maxHeartbeats 1000000

/-!
Extract a lower bound on the off-diagonal compressed form.
K is the Euclidean norm of the leading R singular values,
r is the square root of R. The high tail is charged twice.
-/

theorem near_deficit {ν K N : ℝ} (small : ν ^ 2 ≤ 1)
    (pos : 0 ≤ K) (near : N ^ 2 ≤ (1 - ν ^ 2) * K ^ 2) :
    N ≤ (1 - ν ^ 2 / 2) * K := by
  have h : 0 ≤ (1 - ν ^ 2 / 2) * K := mul_nonneg (by linarith) pos
  have b : N ^ 2 ≤ ((1 - ν ^ 2 / 2) * K) ^ 2 := by
    linarith [sq_nonneg (ν ^ 2 * K)]
  by_contra! h'
  nlinarith

theorem off_block_bound {ν K N F D r H : ℝ}
    (small : ν ^ 2 ≤ 1) (pos : 0 ≤ K) (hr : 0 ≤ r)
    (signal : ν ^ 2 * D * r / 8 ≤ K)
    (near : N ^ 2 ≤ (1 - ν ^ 2) * K ^ 2)
    (price : K ≤ N + F + 2 * H * r)
    (wide : 64 * H ≤ ν ^ 4 * D) :
    ν ^ 4 * D * r / 32 ≤ F := by
  have aux := near_deficit small pos near
  have grow := mul_le_mul_of_nonneg_left signal (sq_nonneg ν)
  have paid := mul_le_mul_of_nonneg_right wide hr
  linarith

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A common signed family of R-column tests suffices in the central
    estimate. The input and output masses are separate. -/
theorem block_signal (s : Finset ι) (v : ι → E) (near : ι → ℝ)
    {ν D r K N F H W S : ℝ}
    (small : ν ^ 2 ≤ 1) (pos : 0 ≤ K) (hr : 0 ≤ r)
    (seen : ν ^ 2 * r ^ 2 / 32 ≤ W) (mixed : D ^ 2 * W ≤ S)
    (seenOut : ν ^ 2 * S ≤ K ^ 2)
    (escape : ∀ i ∈ s, near i ^ 2 ≤ (1 - ν ^ 2) * ‖v i‖ ^ 2)
    (test : ∀ ε : ι → Bool, ‖∑ i ∈ s, (if ε i then v i else -v i)‖ ^ 2 ≤ K ^ 2)
    (orth : N ^ 2 = ∑ i ∈ s, near i ^ 2)
    (price : K ≤ N + F + 2 * H * r)
    (wide : 64 * H ≤ ν ^ 4 * D) :
    ν ^ 4 * D * r / 32 ≤ F :=
  off_block_bound small pos hr (trimmed_signal pos seen mixed seenOut)
    (orth.le.trans (near_compression s v near ν K small escape test)) price wide

#print axioms Overlap.Moments.near_deficit
#print axioms Overlap.Moments.off_block_bound
#print axioms Overlap.Moments.block_signal

end Overlap.Moments
