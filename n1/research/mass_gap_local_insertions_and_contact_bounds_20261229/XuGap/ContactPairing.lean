import Mathlib

/-!
A weighted version of the positive-pair estimate.  The two factors are on
one measure space.  The actual exterior bound, and the two signed estimates
for nonnegative linear readings, remain explicit hypotheses.
-/
namespace XuGap.ContactPairing

open MeasureTheory Finset

theorem paired_young (x y u v s t : ℝ) (h : u ^ 2 = x) (k : v ^ 2 = y) :
    2 * s * t * (u * v) ≤ t ^ 2 * x + s ^ 2 * y := by
  rw [← h, ← k]
  nlinarith [sq_nonneg (t * u - s * v)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem weighted_reading (P Q W : Ω → ℝ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hp : ∀ ω, 0 ≤ P ω) (hq : ∀ ω, 0 ≤ Q ω)
    (ip : Integrable (fun ω => W ω ^ 2 * P ω) μ) (iq : Integrable Q μ)
    (ic : Integrable (fun ω => W ω * Real.sqrt (P ω) * Real.sqrt (Q ω)) μ)
    (bp : (∫ ω, W ω ^ 2 * P ω ∂μ) ≤ s ^ 2)
    (bq : (∫ ω, Q ω ∂μ) ≤ t ^ 2) :
    (∫ ω, W ω * Real.sqrt (P ω) * Real.sqrt (Q ω) ∂μ) ≤ s * t := by
  have h : ∀ ω, 2 * s * t * (W ω * Real.sqrt (P ω) * Real.sqrt (Q ω)) ≤
      t ^ 2 * (W ω ^ 2 * P ω) + s ^ 2 * Q ω := by
    intro ω
    apply paired_young
    · rw [mul_pow, Real.sq_sqrt (hp ω)]
    · rw [Real.sq_sqrt (hq ω)]
  have b := integral_mono (ic.const_mul (2 * s * t))
    ((ip.const_mul (t ^ 2)).add (iq.const_mul (s ^ 2))) h
  simp only [Pi.add_apply] at b
  rw [integral_const_mul, integral_add (ip.const_mul _) (iq.const_mul _),
    integral_const_mul, integral_const_mul] at b
  apply le_of_mul_le_mul_left _ (show 0 < 2 * s * t by positivity)
  calc
    _ ≤ _ := b
    _ ≤ t ^ 2 * s ^ 2 + s ^ 2 * t ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left bp (sq_nonneg t))
        (mul_le_mul_of_nonneg_left bq (sq_nonneg s))
    _ = _ := by ring

/-- Sum the bounds for every assignment in the complete paired expansion. -/
theorem full_reading {ι : Type*} (A : Finset ι) (K W : Ω → ℝ)
    (P Q : ι → Ω → ℝ) (s t : ι → ℝ) (B : ℝ)
    (hs : ∀ i ∈ A, 0 < s i) (ht : ∀ i ∈ A, 0 < t i)
    (hp : ∀ i ∈ A, ∀ ω, 0 ≤ P i ω) (hq : ∀ i ∈ A, ∀ ω, 0 ≤ Q i ω)
    (ip : ∀ i ∈ A, Integrable (fun ω => W ω ^ 2 * P i ω) μ)
    (iq : ∀ i ∈ A, Integrable (Q i) μ)
    (ic : ∀ i ∈ A, Integrable
      (fun ω => W ω * Real.sqrt (P i ω) * Real.sqrt (Q i ω)) μ)
    (ik : Integrable K μ)
    (pair : ∀ ω, K ω ≤ ∑ i ∈ A, W ω * Real.sqrt (P i ω) * Real.sqrt (Q i ω))
    (bp : ∀ i ∈ A, (∫ ω, W ω ^ 2 * P i ω ∂μ) ≤ s i ^ 2)
    (bq : ∀ i ∈ A, (∫ ω, Q i ω ∂μ) ≤ t i ^ 2)
    (bound : ∀ i ∈ A, s i * t i ≤ B) :
    (∫ ω, K ω ∂μ) ≤ (A.card : ℝ) * B := by
  calc
    _ ≤ ∫ ω, (∑ i ∈ A, W ω * Real.sqrt (P i ω) * Real.sqrt (Q i ω)) ∂μ :=
      integral_mono ik (integrable_finset_sum _ ic) pair
    _ = ∑ i ∈ A, ∫ ω, W ω * Real.sqrt (P i ω) * Real.sqrt (Q i ω) ∂μ :=
      integral_finset_sum A ic
    _ ≤ ∑ _i ∈ A, B := by
      apply sum_le_sum
      intro i hi
      exact (weighted_reading _ _ _ (hs i hi) (ht i hi) (hp i hi) (hq i hi)
        (ip i hi) (iq i hi) (ic i hi) (bp i hi) (bq i hi)).trans (bound i hi)
    _ = _ := by simp

end XuGap.ContactPairing
#print axioms XuGap.ContactPairing.paired_young
#print axioms XuGap.ContactPairing.weighted_reading
#print axioms XuGap.ContactPairing.full_reading
