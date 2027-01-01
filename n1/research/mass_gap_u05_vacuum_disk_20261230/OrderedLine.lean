import SeaDisk.Relabel

/-! The full ordered source polynomial and the sum of its possible differentiated pairs. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r : ℕ}
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix
variable {N : ℕ} [NeZero N]
open Equiv Finset
variable {A B : Kernel N} {f : Rows N k}

def rowLine (A B : Kernel N) (r : ℕ) (f : Rows N k) :=
  C (factor r)⁻¹ *
    ∑ π : SlotPerm N, C (orientation π * singles f π) * pairPoly A B k r π

theorem row_degree (A B : Kernel N) (r : ℕ) (f : Rows N k) :
    (rowLine A B r f).natDegree ≤ r := by
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_sum_le_of_forall_le
  intro π _
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  exact (sum_le_sum fun _ _ => entry_degree _ _ _ _).trans (by simp)

theorem row_value (h : k+2*r = N) (A B : Kernel N) (f : Rows N k) (z : ℂ) :
    (rowLine A B r f).eval z = orderedWord N k (A + z • B) f := by
  rw [ordered_balance _ _ h,div_eq_mul_inv,mul_comm _ (factor r)⁻¹]
  simp only [rowLine,eval_mul,eval_C,eval_finset_sum,pairPoly_eval,alternate,integrand,mul_assoc]

theorem row_rate (A B : Kernel N) (r : ℕ) (f : Rows N k) (z : ℂ) :
    (derivative (rowLine A B r f)).eval z =
      (factor r)⁻¹ * ∑ a : Fin r, alternate (summand (A+z • B) B f a) := by
  simp only [rowLine,derivative_C_mul,derivative_sum,eval_mul,eval_C,
    eval_finset_sum,pairPoly_rate,mul_sum,alternate,summand,mul_assoc]
  rw [sum_comm]

#print axioms SeaDisk.rowLine
#print axioms SeaDisk.row_degree
#print axioms SeaDisk.row_value
#print axioms SeaDisk.row_rate

end SeaDisk
end
