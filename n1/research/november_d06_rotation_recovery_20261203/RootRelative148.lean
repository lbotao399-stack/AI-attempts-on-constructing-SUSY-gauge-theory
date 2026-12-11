import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

namespace D06RootRelative148

/-- Local lift relation uses the physical source displacements from the two stored links. -/
theorem torusNoWrap (N u v k : ℤ) (hN : 0 < N) (hu : -N < u-v) (hv : u-v < N)
    (hr : u-v=k*N) : u=v := by
  have hk : k=0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hx : k*N ≤ -1*N := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hN)
      omega
    · have hx : 1*N ≤ k*N := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hN)
      omega
  subst k
  omega

/-- b is measured at y, a at x, c=y−x, r=z'−z. -/
theorem relativeMoment (a b c r : ℚ) (hr : r=b-a+c) :
    2*a*b=a^2+b^2-r^2+2*c*(b-a)+c^2 := by rw [hr]; ring

/-- Moving both source first moments to the left insertion anchor. -/
theorem commonAnchor (a b c : ℚ) : a*b = a*(b+c)-a*c := by ring

/-- Aggregate scalar pairings; no commutation of K₂ through P, G or W. -/
theorem cancelProjectedEnd {R : Type*} [Ring R] (ul zl p wr ow endpoints : R) :
    -(ul+zl)*p*wr + ul*wr + ow + endpoints =
    -zl*p*wr + ul*(1-p)*wr + ow + endpoints := by noncomm_ring

/-- Polynomial in two test vectors underlying axis−diagonal channel. -/
def shear (r s : Fin 4 → ℚ) : ℚ :=
  6 * (∑ i, (r i)^2*(s i)^2) -
  (∑ i, (r i)^2)*(∑ i, (s i)^2) - 2*(∑ i, r i*s i)^2

/-- Trace in source direction vanishes for every fixed actual insertion hop. -/
theorem sourceTrace (s : Fin 4 → ℚ) :
    (∑ j : Fin 4, shear (fun i => if i=j then 1 else 0) s)=0 := by
  simp [shear, Fin.sum_univ_four]
  ring

theorem moveBudget : (-(9:ℚ)-15/32+2+4+2+15/16) = -17/32 := by norm_num
theorem wardBudget : (-(9:ℚ)-15/32+1/2+4+2+15/16) = -65/32 := by norm_num
/-- Smooth endpoint localization retains hopping powers in the signed matrix. -/
theorem windowExpansion (a b c : ℚ) :
  c*(a-c/2)*(b+c/2)*(b-a+c) =
     c*(a*b^2-a^2*b) + c^2*(2*a*b-a^2/2-b^2/2) +
     c^3*(3*a/4-3*b/4)-c^4/4 := by ring

theorem smoothWindowPrices :
    ((2:ℚ)/3-3*(2/9)=0) ∧
    (-(6:ℚ)-15/48+2+1/3= -191/48) ∧
    (-(6:ℚ)-15/48+2+4/3= -143/48) ∧
    (-(6:ℚ)-15/48+2+15/16= -27/8) := by norm_num

#print axioms windowExpansion
#print axioms smoothWindowPrices
#print axioms torusNoWrap
#print axioms relativeMoment
#print axioms commonAnchor
#print axioms cancelProjectedEnd
#print axioms sourceTrace
#print axioms moveBudget
#print axioms wardBudget
end D06RootRelative148
