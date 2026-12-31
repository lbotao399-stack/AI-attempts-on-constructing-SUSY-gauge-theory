import SeaDisk.OrderedLine
import XuGap.TopOrientation

/-! The change in the first pair is an appended pair of source rows, without contraction of the source prefix. -/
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

def push (f : Rows N k) (B : Kernel N) (x : Fin N) :=
  appendRows f (basisRow x) (B x)

theorem insert_sum (A B : Kernel N) (r : ℕ) (f : Rows N k) (i : Fin N → Fin N) :
    summand A B f (0:Fin (r+1)) i = ∑ x, integrand A r (push f B x) i := by
  simp only [summand,first_change,integrand,push,append_product,basisRow,
    ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  ring

theorem marked_sum (h : k+2*(r+1) = N) (A B : Kernel N) (f : Rows N k) :
    alternate (summand A B f (0:Fin (r+1))) =
      (∑ x, orderedWord N (k+2) A (push f B x)) * factor r := by
  rw [sum_mul]
  simp_rw [← alternate_balance _ _ (show k+2+2*r = N by omega)]
  simp only [alternate,insert_sum,mul_sum]
  rw [sum_comm]

#print axioms SeaDisk.push
#print axioms SeaDisk.insert_sum
#print axioms SeaDisk.marked_sum

end SeaDisk
end
