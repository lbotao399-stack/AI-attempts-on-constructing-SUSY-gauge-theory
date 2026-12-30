import EbPWidth

/-! Sum of the zeroth term and all binomial commutator terms. -/
noncomputable section
open scoped NNReal
open SlabTransfer SlabCoefficients
namespace SlabDensity
variable {I : Type}

theorem correction (a : Pair I) (h : ℝ≥0) {D : ℝ} (d : 0 ≤ D) (n k j₀ : ℕ) :
    cost (summand a (width n) h (D * (width n : ℝ)⁻¹ ^ (k+j₀+1)) 1 0 0) ≤
      D * (width n : ℝ)⁻¹ ^ (k+(j₀+3)) := by
  have p : 0 < (width n : ℝ) := width_pos n
  have i : 1 ≤ (width n : ℝ)⁻¹ := (one_le_inv₀ p).mpr (width_le n)
  simp only [cost,summand,norm_one,one_mul,pow_zero,mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ i (by omega)) d

theorem total_cost (a b : Pair I) (h : ℝ≥0) {D : ℝ} (d : 0 ≤ D) (n k j₀ : ℕ) :
    (∑ i, cost (terms a b (width n) h (D * (width n : ℝ)⁻¹ ^ (k+j₀+1))
      (D * (width n : ℝ)⁻¹ ^ k) (j₀+3) i)) ≤
        factor k (j₀+3) * D * (scale n ^ (k+(j₀+3)))⁻¹ := by
  rw [← convert_cost,Fin.sum_univ_succ]
  simp only [terms,Fin.cases_zero,Fin.cases_succ,power_cost]
  rw [charge,add_mul,one_mul,Finset.sum_mul]
  exact add_le_add (correction a h d n k j₀) le_rfl

#print axioms SlabDensity.correction
#print axioms SlabDensity.total_cost
end SlabDensity
