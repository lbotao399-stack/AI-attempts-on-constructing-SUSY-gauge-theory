import SeaDisk.Insert

/-! Iterating the insertion rule gives the successive Taylor coefficients with the exact factorial. -/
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

theorem coeff_step (h : k+2*(r+1) = N) (A B : Kernel N) (f : Rows N k) (j : ℕ) :
    (rowLine A B (r+1) f).coeff (j+1) * ((j+1).factorial:ℂ) =
      (2:ℂ)⁻¹ * ∑ x, (rowLine A B r (push f B x)).coeff j * (j.factorial:ℂ) := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_assoc,
    ← coeff_derivative,insert_pair h,coeff_C_mul,finset_sum_coeff,mul_assoc,sum_mul]

theorem zeroth (h : k+2*r = N) (A B : Kernel N) (f : Rows N k) :
    (rowLine A B r f).coeff 0 = orderedWord N k A f := by
  rw [coeff_zero_eq_eval_zero,row_value h,zero_smul,add_zero]

#print axioms SeaDisk.coeff_step
#print axioms SeaDisk.zeroth

end SeaDisk
end
