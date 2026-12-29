import Extension

noncomputable section
namespace Overlap.Moments
set_option maxHeartbeats 1000000

/-!
P k is the separated norm with k pairs added back. The product
of the Hilbert-Schmidt costs is paid at the final order for large
rank. Small rank needs the lower orders too.
-/

theorem charge_order (P : ℕ → ℝ) (n : ℕ) {B C M : ℝ}
    (hb : 0 ≤ B) (hc : 0 ≤ C)
    (pos : 0 ≤ P 0) (major : ∀ k ≤ n, P k ≤ M)
    (cases : B ≤ C ∨ (∀ k < n, B * P k ≤ C * P (k+1))) :
    B ^ n * P 0 ≤ C ^ n * M := by
  rcases cases with h | h
  · exact mul_le_mul (pow_le_pow_left₀ hb h n) (major 0 (by omega)) pos (pow_nonneg hc n)
  · exact (repeated_promotion P n hb hc h).trans
      (mul_le_mul_of_nonneg_left (major n le_rfl) (pow_nonneg hc n))

variable {ι : Type*}

/-- Each matching uses a possibly different separated norm sequence.
    'extra' is one for the high-row correction, zero for the low trace. -/
theorem matching_price (s : Finset ι) (size : ι → ℕ) (P : ι → ℕ → ℝ)
    (extra : ℕ) {B C M N : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (pos : ∀ i ∈ s, 0 ≤ P i 0)
    (major : ∀ i ∈ s, ∀ k ≤ size i + extra, P i k ≤ M)
    (cases : B ≤ C ∨ (∀ i ∈ s, ∀ k < size i + extra, B * P i k ≤ C * P i (k+1)))
    (expand : N ≤ ∑ i ∈ s, B ^ size i * P i 0) :
    B ^ extra * N ≤ (∑ i ∈ s, C ^ (size i + extra)) * M := by
  refine (mul_le_mul_of_nonneg_left expand (pow_nonneg hb extra)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [← mul_assoc, mul_comm (B ^ extra), ← pow_add]
  apply charge_order (P i) (size i + extra) hb hc (pos i hi) (major i hi)
  exact cases.imp_right (fun h ↦ h i hi)

/-- Separate the one marked high incidence from the ordinary
    [target, broad) terms. The latter lose one matched pair. -/
theorem marked_high {D X Y A B C R S p : ℝ}
    (p0 : 0 ≤ p) (b0 : 0 ≤ B) (c0 : 0 ≤ C)
    (restrict : D * X ≤ Y + p * B * A)
    (tested : Y ≤ R) (smaller : A ≤ C * S)
    (charged : B * S ≤ R) :
    D * X ≤ (1 + p * C) * R := by
  have h := mul_le_mul_of_nonneg_left smaller (mul_nonneg p0 b0)
  have k := mul_le_mul_of_nonneg_left charged (mul_nonneg p0 c0)
  linarith

#print axioms Overlap.Moments.charge_order
#print axioms Overlap.Moments.matching_price
#print axioms Overlap.Moments.marked_high

end Overlap.Moments
