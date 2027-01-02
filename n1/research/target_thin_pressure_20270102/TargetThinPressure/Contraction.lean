import TargetThinPressure.Rows

/-! Column contractivity controls every row. A diagonal entry of the output Gram matrix has square bounded by the diagonal entry of its square. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D R : Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem entry_le_sq (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ^ 2 ≤ ‖vec A i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.single_le_sum (f := fun k => ‖A i k‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)

theorem row_contraction {u : ℝ} (hu : 0 ≤ u)
    (e : Aᴴ * A + u • (Bᴴ * B) = 1) (i : ι) : ‖vec A i‖ ≤ 1 := by
  have h := congrArg (fun Q => A * Q * Aᴴ) e
  have a : (A * Aᴴ) * (A * Aᴴ)ᴴ + u • ((A * Bᴴ) * (A * Bᴴ)ᴴ) = A * Aᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,mul_add,add_mul,
      mul_smul_comm,smul_mul_assoc,mul_one,mul_assoc] using h
  have b := congrArg (fun Q : Matrix ι ι ℂ => (Q i i).re) a
  simp only [Matrix.add_apply,Matrix.smul_apply,row_sq,Complex.add_re,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at b
  have r := entry_le_sq (A * Aᴴ) i i
  rw [row_sq,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at r
  have y : (‖vec A i‖ ^ 2) ^ 2 ≤ ‖vec A i‖ ^ 2 := by
    linarith only [r,b,mul_nonneg hu (sq_nonneg ‖vec (A * Bᴴ) i‖)]
  have z : ‖vec A i‖ ^ 2 ≤ 1 := by nlinarith
  nlinarith

end
end TargetThinPressure

#print axioms TargetThinPressure.entry_le_sq
#print axioms TargetThinPressure.row_contraction
