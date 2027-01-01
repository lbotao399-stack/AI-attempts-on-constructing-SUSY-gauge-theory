import ActualOldNativeGaussianPartitionDet432
/-! Original Gaussian partition at actual covariance, with optional
true positive scale s=y/a0. This is determinant of covariance,
not a principal precision block. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeSqrtPow432(s:ℝ)(hs:0≤s)(n:ℕ):
    Real.sqrt (s^n)=(Real.sqrt s)^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ,Real.sqrt_mul (pow_nonneg hs n),ih,pow_succ]
theorem actualOldNativeGaussianCovariancePartition432(C:Matrix I I ℝ)(hC:C.PosDef)(s:ℝ)(hs:0<s):
    originalGaussianPartition944 ((s•C)⁻¹)=(Real.sqrt (2*Real.pi*s))^(Fintype.card I)*Real.sqrt C.det:=by
  have hP:(s•C).PosDef:=hC.smul hs
  rw [actualOldNativeGaussianPartitionDet432 _ hP.inv,Matrix.det_nonsing_inv,Ring.inverse_eq_inv',Real.sqrt_inv,div_inv_eq_mul,
    Matrix.det_smul,Real.sqrt_mul (pow_nonneg hs.le _),actualOldNativeSqrtPow432 s hs.le,
    Real.sqrt_mul (by positivity :0≤2*Real.pi) s,mul_pow]
  ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianCovariancePartition432
