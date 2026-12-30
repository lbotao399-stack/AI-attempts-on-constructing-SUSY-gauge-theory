import XuGap.WardDeflatedProduct

/-!
# Scalar thresholds give lower bounds for every fractional deletion
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

def threshold (k : ℕ) (t : ℝ) := 1 + (∑ i, min (x i) t) - k * t

theorem halfspace (s t z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    min s t ≤ s * (1-z) + z * t := by
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left s t) (sub_nonneg.mpr hz')
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right s t) hz
  linarith

omit [DecidableEq I] in
theorem dual_bound {z : I → ℝ} {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (hz : Fits z k) :
    threshold x k t ≤ remaining x z := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    fun (i : I) _ => halfspace (x i) t (z i) (hz.1 i) (hz.2.1 i)
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at h
  unfold threshold remaining
  linarith [mul_le_mul_of_nonneg_right hz.2.2 ht]

theorem dual_cut (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    threshold x k t ≤ residual x k := by
  obtain ⟨u,hu,he⟩ := minimize x k
  rw [← he,← picked_spare]
  exact dual_bound _ ht (fits_picked hu)

#print axioms XuGap.WardDeflated.threshold
#print axioms XuGap.WardDeflated.halfspace
#print axioms XuGap.WardDeflated.dual_bound
#print axioms XuGap.WardDeflated.dual_cut

end XuGap.WardDeflated
