import ThermalWords.DualRows

/-! Row change on an array in a complex algebra. Multiplication of entries keeps its order. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {I : Type} [Fintype I] (R S : Matrix I I ℂ) (x y : I → A)

def rows (R : Matrix I I ℂ) (x : I → A) (i : I) : A := ∑ j, R i j • x j

theorem rows_one [DecidableEq I] : rows 1 x = x := by
  funext i
  simp [rows,Matrix.one_apply,ite_smul]

theorem rows_add : rows (R+S) x = rows R x + rows S x := by
  funext i
  simp [rows,add_smul,Finset.sum_add_distrib]

theorem add_rows : rows R (x+y) = rows R x + rows R y := by
  funext i
  simp [rows,smul_add,Finset.sum_add_distrib]

theorem rows_scale (r : ℂ) : rows (r • R) x = r • rows R x := by
  funext i
  simp [rows,smul_smul,Finset.smul_sum]

theorem scale_rows (r : ℂ) : rows R (r • x) = r • rows R x := by
  funext i
  simp [rows,smul_smul,Finset.smul_sum,mul_comm r]

theorem rows_mul : rows (R*S) x = rows R (rows S x) := by
  funext i
  simp only [rows,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem rows_suffix (T : A) : rows R (fun i => x i * T) = fun i => rows R x i * T := by
  funext i
  simp [rows,Finset.sum_mul,smul_mul_assoc]

theorem rows_prefix (T : A) : rows R (fun i => T * x i) = fun i => T * rows R x i := by
  funext i
  simp [rows,Finset.mul_sum,mul_smul_comm]

#print axioms ThermalWords.rows
#print axioms ThermalWords.rows_one
#print axioms ThermalWords.rows_add
#print axioms ThermalWords.add_rows
#print axioms ThermalWords.rows_scale
#print axioms ThermalWords.scale_rows
#print axioms ThermalWords.rows_mul
#print axioms ThermalWords.rows_suffix
#print axioms ThermalWords.rows_prefix

end ThermalWords
end
