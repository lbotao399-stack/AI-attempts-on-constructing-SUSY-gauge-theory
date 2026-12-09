import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! Algebraic part of the conditional marginal mass score certificate. No
assertion of reflection positivity or of a decay bound for an unshifted mass. -/
namespace D06ConditionalMassScore
open Finset

/-- The discrete source roster has exactly two squares at an individual
strict thermal gap; each arc may have its own weight. For the static atom
use only one of the terms. -/
theorem forwardReturnRoster {ι : Type*} (T : Finset ι)
    (c r s : ι → ℝ) (F R : ℝ) :
    (∑ i ∈ T, ∑ j ∈ T, c i * c j * (F*r i*r j + R*s i*s j))
    = F * (∑ i ∈ T, c i*r i)^2 + R * (∑ i ∈ T, c i*s i)^2 := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact symmetric compensated three-slice roster in the two clock arcs. -/
theorem symmetricShiftAtGap (u v F R : ℝ) :
    F*(1-2*u+u^2)^2 + R*(1-2*v+v^2)^2 =
      F*(1-u)^4 + R*(1-v)^4 := by ring

/-- First and second difference prices at the physical clock b=1/a.
The shift is in fine sites, not a continuum derivative. -/
theorem fineShiftPrices (a B l : ℝ) :
    (l*a)^2*(B*a)=B*l^2*a^3 ∧ (l*a)^4*(B*a)=B*l^4*a^5 := by
  constructor <;> ring

end D06ConditionalMassScore
