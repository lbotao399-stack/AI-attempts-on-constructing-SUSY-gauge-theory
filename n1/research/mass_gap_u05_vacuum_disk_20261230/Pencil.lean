import SeaDisk.Factors
import XuGap.MonomialVacuum

/-! Ordered Pfaffian on an affine line of kernels, with its actual orientation and degree. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix
variable {N : ℕ} [NeZero N]

def entry (A B : Kernel N) (i j : Fin N) : ℂ[X] :=
  C (A i j) + X * C (B i j)

omit [NeZero N] in
theorem entry_degree (A B : Kernel N) (i j : Fin N) : (entry A B i j).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le (by simp)
    ((natDegree_mul_C_le _ _).trans (by simp))

def paired (A B : Kernel N) (d : ℕ) (π : SlotPerm N) :=
  ∏ j : Fin d, entry A B (π (first N 0 j)) (π (second N 0 j))

theorem paired_degree (A B : Kernel N) (d : ℕ) (π : SlotPerm N) :
    (paired A B d π).natDegree ≤ d := by
  apply (natDegree_prod_le _ _).trans
  exact (Finset.sum_le_sum fun _ _ => entry_degree _ _ _ _).trans (by simp)

theorem paired_value (A B : Kernel N) (d : ℕ) (π : SlotPerm N) (z : ℂ) :
    (paired A B d π).eval z = pairs (A + z • B) 0 d π := by
  simp only [paired,eval_prod,entry,eval_add,eval_C,eval_mul,eval_X,pairs,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

#print axioms SeaDisk.entry
#print axioms SeaDisk.entry_degree
#print axioms SeaDisk.paired
#print axioms SeaDisk.paired_degree
#print axioms SeaDisk.paired_value

end SeaDisk
end
