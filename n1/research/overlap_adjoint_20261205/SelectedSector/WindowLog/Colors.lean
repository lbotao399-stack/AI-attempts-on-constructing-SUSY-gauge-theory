import WindowLog.Trace

/-! Both determinant series at the level of physical blocks. The series starts at power n+1. Signs are extracted from the ordered products only after multiplication. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPhysicalWindowResidual851 Matrix Filter MeasureTheory Set
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]
    {A C : Matrix (X × Fin 3) (X × Fin 3) ℝ} {O : NativeWindowRoster (X × Fin 3)}
    {M B q : ℝ} (p : A.PosDef) (h : Bound A O M B q)

def blockTrace (A : Matrix (X × Fin 3) (X × Fin 3) ℝ) (x : X) :=
  (A.submatrix (Prod.mk x) (Prod.mk x)).trace

omit [Fintype X] [DecidableEq X] in
theorem blockTrace_eq (A : Matrix (X × Fin 3) (X × Fin 3) ℝ) (x : X) :
    blockTrace A x = ∑ c, A (x,c) (x,c) := rfl

theorem signed_term (A : Matrix (X × Fin 3) (X × Fin 3) ℝ)
    (O : NativeWindowRoster (X × Fin 3)) (x : X) (n : ℕ) (u : ℝ) :
    (∑ c, term A O (x,c) n u) = (-1:ℝ)^(n+1) *
      blockTrace (actualRtilde A O u * actualDefect A O u ^ (n+1)) x := by
  simp only [term,← neg_one_smul ℝ (actualDefect A O u),smul_pow,Matrix.mul_smul,
    Matrix.smul_apply,smul_eq_mul,blockTrace_eq,Finset.mul_sum]

include p h in
theorem color_integral (x : X) :
    (∑ c, ∑' n, ∫ u in Ioi 0, term A O (x,c) n u) =
      ∑' n, (-1:ℝ)^(n+1) * ∫ u in Ioi 0,
        blockTrace (actualRtilde A O u * actualDefect A O u ^ (n+1)) x := by
  rw [← Summable.tsum_finsetSum (f := fun c n => ∫ u in Ioi 0, term A O (x,c) n u)
    (fun c _ => (entry_sum p h (x,c)).summable)]
  refine tsum_congr fun n => ?_
  rw [← integral_finsetSum _ (f := fun c => term A O (x,c) n)
    (fun c _ => (integrated p h (x,c) n).1)]
  simp_rw [signed_term,integral_const_mul]

include p h in
theorem blocks_det :
    Real.log A.det = (∑ x, ∑ c, localLog p O (x,c)) -
      ∑ x, ∑' n, (-1:ℝ)^(n+1) * ∫ u in Ioi 0,
        blockTrace (actualRtilde A O u * actualDefect A O u ^ (n+1)) x := by
  rw [precision_det p h,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [color_integral p h]

theorem blocks_covariance (a : A.PosDef) (c : C.PosDef) (s : ‖A*C-1‖ < 1) :
    Real.log C.det = -Real.log A.det +
      ∑ x, ∑' n : ℕ, (-1:ℝ)^n / ((n:ℝ)+1) * blockTrace ((A*C-1)^(n+1)) x := by
  rw [covariance_sum a c s,Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Summable.tsum_finsetSum (f := fun j => closedTerm A C (x,j))
    (fun j _ => closed_absolute s (x,j))]
  simp only [closedTerm,blockTrace_eq,Finset.mul_sum]

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.blockTrace
#print axioms XuGap.WindowLog.blockTrace_eq
#print axioms XuGap.WindowLog.signed_term
#print axioms XuGap.WindowLog.color_integral
#print axioms XuGap.WindowLog.blocks_det
#print axioms XuGap.WindowLog.blocks_covariance
