import SeaDisk.Pencil

/-! A literal polynomial over the complex numbers for the finite Grassmann vacuum coefficient. -/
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

def pfLine (A B : Kernel N) (d : ℕ) :=
  (∑ π : SlotPerm N, C (orientation π) * paired A B d π) * C (factor d)⁻¹

theorem pf_degree (A B : Kernel N) (d : ℕ) :
    (pfLine A B d).natDegree ≤ d := by
  apply (natDegree_mul_C_le _ _).trans
  exact natDegree_sum_le_of_forall_le _ _ fun π _ =>
    (natDegree_C_mul_le _ _).trans (paired_degree A B d π)

theorem pf_value (A B : Kernel N) (e : 2*d = N) (z : ℂ) :
    (pfLine A B d).eval z = pfaffianOrdered N (A+z • B) := by
  rw [pfaffian_sum _ e,div_eq_mul_inv,pfLine,eval_mul,eval_C,eval_finset_sum]
  simp only [eval_mul,paired_value,eval_C]

#print axioms SeaDisk.pfLine
#print axioms SeaDisk.pf_degree
#print axioms SeaDisk.pf_value

end SeaDisk
end
