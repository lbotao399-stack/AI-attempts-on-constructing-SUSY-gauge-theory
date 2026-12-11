import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace D06Shell138

/-- Bilinear part of the Brownian tower: the finer source predictor and the
coarse one have mixed moment precisely equal to the coarse square moment. -/
theorem predictorDifference {ι : Type*} (s : Finset ι) (p u v : ι → ℝ)
    (h : ∑ i ∈ s, p i * (u i * v i) = ∑ i ∈ s, p i * (v i)^2) :
    ∑ i ∈ s, p i * (u i - v i)^2 =
      (∑ i ∈ s, p i * (u i)^2) - ∑ i ∈ s, p i * (v i)^2 := by
  have eq : ∑ i ∈ s, p i * (u i - v i)^2 =
      (∑ i ∈ s, p i * (u i)^2) + (∑ i ∈ s, p i * (v i)^2)
        - 2 * ∑ i ∈ s, p i * (u i * v i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq,h]
  ring

/-- The smaller conditional-noise Bessel quantity may be used BEFORE
the nonnegative cost is summed over the disjoint shells. -/
theorem contrastCost (e T noise response d2 : ℝ) (hT : 0 ≤ T)
    (hb : e ≤ T*(noise-d2)) (hj : noise ≤ response) :
    e ≤ T*(response-d2) :=
  le_trans hb (mul_le_mul_of_nonneg_left (sub_le_sub_right hj _) hT)

/-- A linkwise cutoff's failure probability for s conditionally independent
normalized symbols. This estimate itself needs no asymptotic constants. -/
theorem productCap (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) (n : ℕ) :
    1 - c^n ≤ (n:ℝ)*(1-c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : c^n ≤ 1 := pow_le_one₀ hc hc'
    have hh := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hc')
    rw [pow_succ, Nat.cast_succ]
    nlinarith

/-- Exact finite colored-singlet matrix-pair pricing with the same hidden law
and centered means. No independent law for the two marks is assumed. -/
theorem connectedShift (joint margX margY errX errY : ℝ) :
    joint - margX*margY -
    (joint - ((margX+errX)*(margY+errY))) =
       margX*errY + margY*errX + errX*errY := by ring

#print axioms predictorDifference
#print axioms contrastCost
#print axioms productCap
#print axioms connectedShift
/-- Real symmetric part of a nearest-layer conjugated off-diagonal block. -/
theorem layerSymmetry (z w b : ℝ) :
   (z*b + w*b)/2 - b = ((z+w)/2-1)*b := by ring

/-- Symmetric (quadratic) weighting pays half the spatial separation price. -/
theorem diffusivePrice (D L x y : ℝ) (hD : D*x=L) (hy : y*x^2=L/2) :
    -(D*x) + y*x^2 = -L/2 := by linarith

#print axioms layerSymmetry
#print axioms diffusivePrice
end D06Shell138
