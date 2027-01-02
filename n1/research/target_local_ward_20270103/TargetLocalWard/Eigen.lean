import TargetLocalWard.Exponential

/-! Exact action of the matrix exponential on both Pauli eigenspaces, without selecting eigenvectors. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}
theorem scalar_exp (z : ℂ) : NormedSpace.exp (z • (1 : Two)) = Complex.exp z • (1 : Two) := by
  simpa only [Algebra.algebraMap_eq_smul_one,Complex.exp_eq_exp_ℂ] using
    (NormedSpace.algebraMap_exp_comm (𝔸:=Two) z).symm

theorem exp_eigen {A P : Two} {z : ℂ} (h : P * A = z • P) :
    P * NormedSpace.exp A = Complex.exp z • P := by
  let +nondep : NormedAlgebra ℚ Two := .restrictScalars ℚ ℂ Two
  have l : SemiconjBy P A (z • (1 : Two)) := by
    change P * A = _ * P
    rw [h,smul_mul_assoc,one_mul]
  have he : P * NormedSpace.exp A = NormedSpace.exp (z • (1 : Two)) * P := l.exp_right
  rw [he,scalar_exp,smul_mul_assoc,one_mul]

theorem paired (a : Fin 3) (z : ℂ) :
    (2 : ℂ) • NormedSpace.exp (z • pauli a) =
    Complex.exp z • ((1 : Two) + pauli a) + Complex.exp (-z) • ((1 : Two) - pauli a) := by
  have p : (1 + pauli a) * (z • pauli a) = z • (1 + pauli a) := by
    rw [mul_smul_comm,add_mul,one_mul,pauli_sq,add_comm]
  have m : (1 - pauli a) * (z • pauli a) = (-z) • (1 - pauli a) := by
    rw [mul_smul_comm,sub_mul,one_mul,pauli_sq,neg_smul,← smul_neg,neg_sub]
  rw [← exp_eigen p,← exp_eigen m,← add_mul,two_smul]
  rw [show 1 + pauli a + (1 - pauli a) = (1 : Two) + 1 by abel,add_mul,one_mul]

end
end TargetLocalWard

#print axioms TargetLocalWard.scalar_exp
#print axioms TargetLocalWard.exp_eigen
#print axioms TargetLocalWard.paired
