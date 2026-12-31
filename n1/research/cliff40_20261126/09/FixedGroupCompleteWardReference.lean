import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace FixedGroupCompleteWardReference

/-- Every current factor contributes one unit either in its positive
derivative order or in the undifferentiated mean census. -/
theorem leaf_grade (i : ℕ) : i-1+1 = i+(if i=0 then 1 else 0) := by
  by_cases h:i=0 <;> simp [h] <;> omega

/-- General fixed-group Laurent versus deviation grading. -/
theorem group_grade (k : ℕ) (i : Fin k → ℕ) (r : ℕ) :
    (∑ j, (i j-1))+r+k = (∑ j, i j)+r+(∑ j, (if i j=0 then 1 else 0)) := by
  have h : (∑ j : Fin k, ((i j-1)+1)) =
      ∑ j : Fin k, (i j+(if i j=0 then 1 else 0)) := by
    exact Finset.sum_congr rfl fun j _ => leaf_grade (i j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  have hk : (∑ _j : Fin k, (1 : ℕ)) = k := by simp
  rw [hk] at h
  omega

/-- Additional Laurent groups have a mean leaf and at least three
deviation orders, so the physical price is at least cubic. -/
theorem extra_mean (z c : ℕ) (hz : 2<z) (h : z≤c+2) :
    1≤c ∧ 3≤z := by omega

/-- The cutoff exponent eta = 1/(100(n+5)) pays every fixed group k≤n. -/
theorem eta_margin (k n : ℝ) (hk : 0≤k) (hn : k≤n) :
    3*(k+3)/(100*(n+5)) ≤ 3/100 := by
  have hp : 0 < 100*(n+5) := by linarith
  apply (div_le_iff₀ hp).2
  nlinarith

/-- A common body-one reference can be factored without changing the
exact deterministic compensator or the complete cold residual. -/
theorem exact_reference {R : Type*} [CommRing R] (C I Q cold good : R)
    (h : C*I=1) :
    Q+cold+good = C*(1+I*((Q-C)+cold+good)) := by
  rw [mul_add, mul_one, ← mul_assoc, h, one_mul]
  ring

#print axioms leaf_grade
#print axioms group_grade
#print axioms extra_mean
#print axioms eta_margin
#print axioms exact_reference
end FixedGroupCompleteWardReference
