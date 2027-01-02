import TargetThinOrders.Preserve
import TargetMassCoefficients.Point

/-! Remove a zero or one conjugate pair of roots from the actual complex polynomial. The argument uses their positions on the imaginary axis before averaging. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter Polynomial TargetMassCoefficients
open scoped Topology ComplexOrder
variable {p : ℂ[X]} {t A : ℝ} {k : ℕ}
def row (p : ℂ[X]) (j : ℕ) : ℝ := (p.coeff j).re

theorem shift (p : ℂ[X]) : row (X * p) = push (row p) := by
  funext j
  cases j with
  | zero => simp [row,push]
  | succ j => simp [row,push, coeff_X_mul]

theorem quadratic (p : ℂ[X]) (x : ℝ) :
    row ((X ^ 2 + C ((x : ℂ) ^ 2)) * p) =
      fun j => push (push (row p)) j + x^2 * row p j := by
  rw [add_mul,sq X,mul_assoc,← shift,← shift]
  funext j
  rw [row,coeff_add,coeff_C_mul,← Complex.ofReal_pow]
  simp only [row, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem factor_shape (hp : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < p.eval (t : ℂ))
    (hi : ∀ z, p.IsRoot z → z.re = 0) (hd : p.natDegree ≠ 0) :
    ∃ f : ℂ[X], f ∣ p ∧ 0 < f.natDegree ∧
      (∀ q, Shape (row q) → Shape (row (f*q))) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < f.eval (t : ℂ) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (fun h => hd (by simp [natDegree, h]))
  by_cases h : z = 0
  · subst z
    refine ⟨X, by simpa using Polynomial.dvd_iff_isRoot.mpr hz, by simp, ?_, ?_⟩
    · intro q hq
      rw [shift]
      exact hq.next
    · intro t ht _
      simpa [Complex.pos_iff] using ht
  refine ⟨X^2 + C ((z.im : ℂ)^2), pair_dvd p z hz h (hi z hz) (real_segment p hp),
    by rw [natDegree_X_pow_add_C]; decide, ?_, ?_⟩
  · intro q hq
    rw [quadratic]
    exact hq.factor (sq_nonneg _)
  · intro t ht _
    rw [eval_add, eval_pow, eval_X, eval_C, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, Complex.pos_iff]
    exact ⟨add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (sq_nonneg z.im), rfl⟩

end
end TargetThinOrders

#print axioms TargetThinOrders.row
#print axioms TargetThinOrders.shift
#print axioms TargetThinOrders.quadratic
#print axioms TargetThinOrders.factor_shape
