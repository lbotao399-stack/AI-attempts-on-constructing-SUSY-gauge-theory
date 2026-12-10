import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
open scoped BigOperators
namespace Mask125
def ch (w : ℚ) := (w+w⁻¹)/2
theorem thinnedEdge (u v h t : ℚ) (hh : 0 ≤ h) (ht : 0 ≤ t) (h1 : t ≤ 1) :
    2*t*h*u*v ≤ h*(u^2+v^2) := by
  nlinarith only [mul_nonneg (mul_nonneg ht hh) (sq_nonneg (u-v)),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) hh) (add_nonneg (sq_nonneg u) (sq_nonneg v))]
theorem uniformGap :
    1 - 6*(12501/100000)*ch (2212/1000) > 1/1250 := by norm_num [ch]
theorem weightedGap :
    1/1250 - 6*(12501/100000 : ℚ)*(2212/1000)*(2/100000) > 1/2000 := by norm_num
theorem chainBudget :
    (2000:ℚ)*(1+400000)^3*7 < 10^22 := by norm_num
theorem ratioBudget (j : ℚ) (hj : 200000 ≤ j) :
    2000*1105*(2*j+3)^2 ≤ 1999*1106*(2*j+1)^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hj), hj]
theorem tailBudget :
    (10^30:ℚ)*2000*(2*200000+1)^2 < (2:ℚ)^180 := by norm_num
theorem physicalBudget (b : ℚ) (h : 7929/10000 ≤ b) :
    3/8 < (473/1000)*b := by linarith
theorem gradeAdd (a b s t : ℚ) (h1 : a≤b) (h2 : s≤t) :
    a+s ≤ b+t := by linarith
theorem noncommDerivative {R : Type*} [Ring R] (g a b : R) :
    (g*b*g)*a*g + g*a*(g*b*g) = g*b*g*a*g + g*a*g*b*g := by simp only [mul_assoc]
theorem truncatedShell {R : Type*} [Ring R] (a b c d : R) :
    (a-c)-(b-d)=(a-b)-(c-d) := by abel
/-- Summation step of the exact corner recurrence. The signed corner rows X,
    regrouped child rows Y and alternating scalar identity rows Z include signs. -/
theorem cornerRecurrence {R σ ι : Type*} [Ring R]
    (S : Finset σ) (I : Finset ι) (Q B : R) (V : ι → R)
    (X Z : σ → R) (Y : ι → σ → R)
    (leftInv : Q*B = 1) (cancel : ∑ s ∈ S, Z s = 0)
    (corner : ∀ s ∈ S, B*X s = Z s + ∑ i ∈ I, V i * Y i s) :
    ∑ s ∈ S, X s = Q * ∑ i ∈ I, V i * ∑ s ∈ S, Y i s := by
  classical
  have h : B * ∑ s ∈ S, X s = ∑ i ∈ I, V i * ∑ s ∈ S, Y i s := by
    calc
      B * ∑ s ∈ S, X s = ∑ s ∈ S, B * X s := Finset.mul_sum ..
      _ = ∑ s ∈ S, (Z s + ∑ i ∈ I, V i * Y i s) := Finset.sum_congr rfl corner
      _ = ∑ i ∈ I, V i * ∑ s ∈ S, Y i s := by
        rw [Finset.sum_add_distrib, cancel, zero_add, Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => (Finset.mul_sum ..).symm)
  calc
    ∑ s ∈ S, X s = (Q * B) * ∑ s ∈ S, X s := by rw [leftInv, one_mul]
    _ = Q * (B * ∑ s ∈ S, X s) := mul_assoc ..
    _ = Q * ∑ i ∈ I, V i * ∑ s ∈ S, Y i s := by rw [h]
#print axioms cornerRecurrence
#print axioms thinnedEdge
#print axioms uniformGap
#print axioms weightedGap
#print axioms chainBudget
#print axioms ratioBudget
#print axioms tailBudget
#print axioms physicalBudget
#print axioms gradeAdd
#print axioms noncommDerivative
#print axioms truncatedShell
end Mask125
