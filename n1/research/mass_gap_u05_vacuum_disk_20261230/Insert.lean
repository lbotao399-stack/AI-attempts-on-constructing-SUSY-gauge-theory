import SeaDisk.Append

/-! One variation appends two source rows with coefficient one half, even when the current kernel is singular. -/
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

theorem every_mark (h : k+2*(r+1) = N) (A B : Kernel N) (f : Rows N k) :
    (∑ a : Fin (r+1), alternate (summand A B f a)) =
      (r+1:ℂ) * ((∑ x, orderedWord N (k+2) A (push f B x)) * factor r) := by
  rw [← marked_sum h]
  conv_lhs =>
    arg 2
    ext a
    rw [uniform_change h A B f a 0]
  simp [Finset.sum_const,nsmul_eq_mul]

theorem cancellation (r : ℕ) (y : ℂ) :
    (factor (r+1))⁻¹ * ((r+1:ℂ)*(y*factor r)) = (2:ℂ)⁻¹*y := by
  have h : (r:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have g := factor_ne r
  rw [factor_next]
  field_simp
  ring

theorem insert_pair (h : k+2*(r+1) = N) (A B : Kernel N) (f : Rows N k) :
    derivative (rowLine A B (r+1) f) = C (2:ℂ)⁻¹ *
      ∑ x, rowLine A B r (push f B x) := by
  apply Polynomial.funext
  intro z
  rw [row_rate,every_mark h,cancellation,eval_mul,eval_C,eval_finset_sum]
  simp only [row_value (show k+2+2*r = N by omega)]

#print axioms SeaDisk.every_mark
#print axioms SeaDisk.cancellation
#print axioms SeaDisk.insert_pair

end SeaDisk
end
