import SeaDisk.Pencil
import Mathlib.Algebra.Polynomial.Derivative

/-! Differentiate a finite product without division by a potentially zero factor. -/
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

theorem product_rule {ι : Type} [DecidableEq ι] (s : Finset ι) (F : ι → ℂ[X]) :
    derivative (∏ a ∈ s, F a) = ∑ j ∈ s, (∏ a ∈ s.erase j, F a) * derivative (F j) := by
  exact Polynomial.derivative_prod (s:=s.val) (f:=F)

theorem product_deriv {ι : Type} [DecidableEq ι] [Fintype ι]
    (F : ι → ℂ[X]) (z : ℂ) :
    (derivative (∏ a, F a)).eval z =
      ∑ j, ∏ a, if a = j then (derivative (F a)).eval z else (F a).eval z := by
  rw [product_rule,eval_finset_sum]
  apply sum_congr rfl
  intro j _
  rw [eval_mul,eval_prod,← prod_erase_mul _ _ (mem_univ j),if_pos rfl]
  congr 1
  apply prod_congr rfl
  intro a h
  rw [if_neg (mem_erase.mp h).1]

omit [NeZero N] in
theorem entry_derivative (A B : Kernel N) (i j : Fin N) :
    derivative (entry A B i j) = C (B i j) := by
  simp [entry,derivative_mul]

#print axioms SeaDisk.product_rule
#print axioms SeaDisk.product_deriv
#print axioms SeaDisk.entry_derivative

end SeaDisk
end
