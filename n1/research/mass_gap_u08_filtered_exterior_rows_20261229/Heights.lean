import ExteriorRead.Trace

/-! Sum the independently chosen height directions before averaging.
Only the original endpoint radius enters the bound. -/

namespace ExteriorRead
open Matrix
open scoped InnerProductSpace

variable {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ]

/-- One unit covector per nonempty height, after conjugation.
Use an arbitrary unit vector in the block when the length vanishes. -/
structure Frame (κ ι : Type) [Fintype κ] [Fintype ι] (R : ℝ) where
  v : κ → EuclideanSpace ℂ ι
  ortho : Orthonormal ℂ v
  r : κ → ℝ
  nonnegative : ∀ i, 0 ≤ r i
  budget : ∑ i, r i ^ 2 ≤ R^2

omit [Fintype ι] [Fintype α] in
noncomputable def asRow (X : Matrix α ι ℂ) (a : α) : EuclideanSpace ℂ ι :=
  (WithLp.equiv 2 (ι → ℂ)).symm (X a)

omit [Fintype ι] [Fintype α] in
noncomputable def response (X : Matrix α ι ℂ) (z : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ α :=
  (WithLp.equiv 2 (α → ℂ)).symm fun a => ⟪z, asRow X a⟫_ℂ

variable {R : ℝ}

noncomputable def col (X : Matrix α ι ℂ) (P : Frame κ ι R) (k : κ) :
    EuclideanSpace ℂ α := (P.r k : ℂ) • response X (P.v k)

theorem response_price (X : Matrix α ι ℂ) (P : Frame κ ι R) :
    ∑ i, ‖response X (P.v i)‖ ^ 2 ≤ energy X := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := Orthonormal.sum_inner_products_le (s := Finset.univ) (asRow X a) P.ortho
  rw [PiLp.norm_sq_eq_of_L2] at h
  exact h

theorem column_sum (X : Matrix α ι ℂ) (P : Frame κ ι R) :
    (∑ k, ‖col X P k‖)^2 ≤ R^2 * energy X := by
  have he : ∀ k, ‖col X P k‖ = P.r k * ‖response X (P.v k)‖ := by
    intro k
    rw [col, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonnegative k)]
  simp only [he]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ P.r (fun i => ‖response X (P.v i)‖)).trans
  exact mul_le_mul P.budget (response_price X P)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem two_column_sum {τ : Type} [Fintype τ] {T : ℝ}
    (X : Matrix α ι ℂ) (P : Frame κ ι R) (Q : Frame τ ι T)
    (hr : 0 ≤ R) (ht : 0 ≤ T) :
    (∑ k, ‖col X P k‖) * (∑ l, ‖col X Q l‖) ≤ R*T * energy X := by
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hr ht) (energy_nonneg X))
  rw [mul_pow]
  exact (mul_le_mul (column_sum X P) (column_sum X Q) (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (energy_nonneg X))).trans (le_of_eq (by ring))

/-- Bessel for one row, also used for the anomalous scalar. -/
theorem row_sum (P : Frame κ ι R) (z : EuclideanSpace ℂ ι) (hr : 0 ≤ R) :
    ∑ k, P.r k * ‖⟪P.v k, z⟫_ℂ‖ ≤ R * ‖z‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
  exact mul_le_mul P.budget (Orthonormal.sum_inner_products_le z P.ortho)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

end ExteriorRead

#print axioms ExteriorRead.Frame
#print axioms ExteriorRead.asRow
#print axioms ExteriorRead.response
#print axioms ExteriorRead.col
#print axioms ExteriorRead.response_price
#print axioms ExteriorRead.column_sum
#print axioms ExteriorRead.two_column_sum
#print axioms ExteriorRead.row_sum
