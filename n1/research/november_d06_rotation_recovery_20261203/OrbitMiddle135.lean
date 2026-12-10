import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace D06OrbitMiddle135

/-- Pointwise decomposition for the actual conditional direction kernel.
The residual positivity uses `residualBounds`; normalization and sampling
of the true radii are separate analytic arguments. -/
theorem flagReconstruction (p k : ℝ) (hp : 0 < p) :
    (1-p) + p*(1+(k-1)/p) = k := by
  field_simp
  ring

theorem residualBounds (p k : ℝ) (hp : 0 < p)
    (hk : |k-1| ≤ p/2) :
    (1/2 : ℝ) ≤ 1+(k-1)/p ∧ 1+(k-1)/p ≤ 3/2 := by
  have h₁ : -(1/2 : ℝ) ≤ (k-1)/p := by
    apply (le_div_iff₀ hp).mpr
    have h := (abs_le.mp hk).1
    linarith
  have h₂ : (k-1)/p ≤ (1/2 : ℝ) := by
    apply (div_le_iff₀ hp).mpr
    have h := (abs_le.mp hk).2
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Density flags reconstruct the entire product, before or after any
site-gauge averaging. This recursive form avoids an independence claim
on the eventual connected components. -/
theorem finiteProductFlags (l : List (ℝ × ℝ))
    (hp : ∀ x ∈ l, 0 < x.1) :
    (l.map (fun x => (1-x.1)+x.1*(1+(x.2-1)/x.1))).prod =
      (l.map Prod.snd).prod := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have h : 0 < x.1 := hp x (by simp)
    simp only [List.map_cons, List.prod_cons]
    rw [flagReconstruction x.1 x.2 h, ih (fun y hy => hp y (by simp [hy]))]

/-- Exact second logarithmic derivative identity in a positive finite gauge
sum. Here `d` and `h` stand for derivatives of the log integrand; the
actual compact Haar differentiation is analytic. -/
theorem finiteLogCurvature {ι : Type*} [Fintype ι]
    (w d h : ι → ℝ) :
    ((∑ i, w i*(d i^2+h i))/(∑ i, w i)) -
        ((∑ i, w i*d i)/(∑ i,w i))^2 =
    ((∑ i,w i*h i)/(∑ i,w i)) + ((∑ i,w i*d i^2)/(∑ i,w i)) -
        ((∑ i,w i*d i)/(∑ i,w i))^2 := by
  simp only [mul_add, Finset.sum_add_distrib, add_div]
  ring

/-- A single component maximum fourth-power cost is bounded by the sum
of the individual fourth-power costs. This implements the marked-radius
extraction without independence of component membership. -/
theorem componentMaxGuard {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → ℝ) (a : ι) (ha : a ∈ s) :
    (1+r a)^4 ≤ ∑ i ∈ s, (1+r i)^4 := by
  exact Finset.single_le_sum (f := fun i => (1+r i)^4)
    (fun i _ => by positivity) ha

/-- Every connected contribution containing a cycle on the native graph
has at least four edges. This price extracts the four activation factors
from the connected-set series at a fixed small t. The graph assertion is
in the mathematical derivation, not asserted for arbitrary graphs. -/
theorem fourActivationFactors (y : ℝ) (m : ℕ) (hy0 : 0 ≤ y)
    (hy : y ≤ 1/2) : y^(4+m) ≤ y^4*(1/2)^m := by
  rw [pow_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hy0 4)
  exact pow_le_pow_left₀ hy0 hy m

#print axioms flagReconstruction
#print axioms residualBounds
#print axioms finiteProductFlags
#print axioms finiteLogCurvature
#print axioms componentMaxGuard
#print axioms fourActivationFactors
end D06OrbitMiddle135
