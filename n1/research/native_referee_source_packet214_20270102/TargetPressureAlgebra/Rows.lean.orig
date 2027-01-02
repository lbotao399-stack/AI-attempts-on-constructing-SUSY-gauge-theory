import TargetThinPressure.Determinant

/-! A positive cap on each row bounds the absolute determinant by their product. This only charges the changed rows in an insertion. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D R : Matrix ι ι ℂ}

def vec (A : Matrix ι ι ℂ) (i : ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (A i)

omit [DecidableEq ι] in
theorem row_sq (A : Matrix ι ι ℂ) (i : ι) :
    (A * Aᴴ) i i = ((‖vec A i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq, EuclideanSpace.norm_sq_eq,
    vec,Complex.ofReal_sum]

theorem det_rows (A : Matrix ι ι ℂ) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (h : ∀ i, ‖vec A i‖ ≤ b i) :
    ‖A.det‖ ≤ ∏ i, b i := by
  let Y := diagonal (fun i => (b i : ℂ)⁻¹) * A
  have hy (i : ι) : ‖vec Y i‖ ≤ 1 := by
    have eq : vec Y i = (b i : ℂ)⁻¹ • vec A i := by
      ext j
      simp [vec,Y,diagonal_mul]
    rw [eq, norm_smul, norm_inv,Complex.norm_real,Real.norm_of_nonneg (hb i).le]
    exact (inv_mul_le_iff₀ (hb i)).mpr (by simpa using h i)
  have ht : (Y * Yᴴ).trace.re ≤ Fintype.card ι := by
    simp only [trace, diag_apply, Complex.re_sum, row_sq, Complex.ofReal_re]
    calc
      _ ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hy i) 2
      _ = _ := by simp
  have hdet := det_unit Y ht
  rw [show Y = diagonal (fun i => (b i : ℂ)⁻¹) * A from rfl,det_mul,det_diagonal,norm_mul,norm_prod] at hdet
  simp only [norm_inv,Complex.norm_real,Real.norm_of_nonneg (hb _).le,
    Finset.prod_inv_distrib] at hdet
  have p := Finset.prod_pos (s := Finset.univ) (fun i _ => hb i)
  simpa using (inv_mul_le_iff₀ p).mp hdet

end
end TargetThinPressure

#print axioms TargetThinPressure.vec
#print axioms TargetThinPressure.row_sq
#print axioms TargetThinPressure.det_rows
