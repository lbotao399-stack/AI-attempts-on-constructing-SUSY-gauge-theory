import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite, representation-theoretic weight bookkeeping and signed-density
stability inequalities only. Not a Lean formalization of the Wilson law.
-/
namespace D06FineWall104

/-- Any exterior basis of the two spin copies of color spin one can use no
more than two positive and two negative unit weights. -/
theorem exteriorWeightCap (p n : ℤ) (hp : 0 ≤ p) (Hp : p ≤ 2)
    (hn : 0 ≤ n) (Hn : n ≤ 2) : -2 ≤ p - n ∧ p - n ≤ 2 := by omega

theorem twoCopySharpAndDimension :
    ((2 : ℤ) - 0 = 2) ∧ (1^2 + 3^2 + 5^2 = (35 : ℕ)) := by decide

/-- Positive-denominator branch. Hypotheses are the two elementary
clipping inequalities (non-expansiveness toward a point in the interval,
and the interval's diameter). This lemma does not assume density comparison
is relative or that rho is bounded below. -/
theorem positiveDensityStability (rho d u v j M : ℝ) 
    (hu : |u| ≤ M) (hv : |v-u| ≤ 2*M)
    (hclip : d*|v-u| ≤ |j-d*u|) :
    rho*|v-u| ≤ |j-rho*u| + 3*M*|rho-d| := by
  have he : j - d*u = (j-rho*u) + (rho-d)*u := by ring
  have he' : |j-d*u| ≤ |j-rho*u| + |rho-d| *M := by
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
  have hcross : (rho-d)*|v-u| ≤ |rho-d| *(2*M) := by
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
  nlinarith [hclip, he', hcross]

/-- Error branch d <= 0 can be set to zero without division. -/
theorem nonpositiveDensityStability (rho d u M : ℝ) (h : 0 ≤ rho)
    (hd : d ≤ 0) (hu : |u| ≤ M) : rho*|u| ≤ |rho-d| *M := by
  have hrs : 0 ≤ rho-d := by linarith
  rw [abs_of_nonneg hrs]
  exact (mul_le_mul_of_nonneg_left hu h).trans
    (mul_le_mul_of_nonneg_right (by linarith) ((abs_nonneg u).trans hu))

#print axioms exteriorWeightCap
#print axioms twoCopySharpAndDimension
#print axioms positiveDensityStability
#print axioms nonpositiveDensityStability
end D06FineWall104
