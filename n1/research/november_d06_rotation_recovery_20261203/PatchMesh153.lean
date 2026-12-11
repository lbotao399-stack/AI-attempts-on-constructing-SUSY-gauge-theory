import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D06PatchMesh153

variable {I X : Type*} [Fintype I] [Fintype X]

-- Exact norm-square partition for arbitrary number of cells.
theorem partitionEnergy (chi : I → X → ℝ) (e : X → ℝ)
    (h : ∀ x, ∑ i, chi i x ^ 2 = 1) :
    (∑ i, ∑ x, chi i x ^ 2 * e x) = ∑ x, e x := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul, h x, one_mul]

-- Direct-sum triangle: 'local' has the lower floor, actual+comm equals it.
theorem gluedFloor {E : Type*} [SeminormedAddCommGroup E]
    (localVec actual comm : E) (g eps n : ℝ)
    (hadd : localVec = actual + comm) (hloc : g*n ≤ ‖localVec‖)
    (herr : ‖comm‖ ≤ eps*n) :
    (g-eps)*n ≤ ‖actual‖ := by
  have ht : ‖localVec‖ ≤ ‖actual‖+‖comm‖ := by
    rw [hadd]
    exact norm_add_le _ _
  linarith

-- Adjacent cutoffs: squared change of both active coordinates.
theorem twoCoordinateDifference (a b c d : ℝ)
    (h1 : a^2+b^2=1) (h2 : c^2+d^2=1) :
    (a-c)^2+(b-d)^2=2-2*(a*c+b*d) := by
  nlinarith

-- Weighted row counting without any factor for the number of patches.
theorem pairRows (p : I → X → ℝ) (w : I → ℝ) (b : ℝ)
    (h : ∀ x, (∑ i, w i * p i x) ≤ b) :
    (∑ i, w i * ∑ x, p i x) ≤ ∑ _x : X, b := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun x _ => h x

-- Keep half the CT exponential for the sum over the actual lattice.
theorem splitDecay (c r s d : ℝ) (hc : 0≤c) (h : d ≤ r+s) :
    Real.exp (-2*c*r) * Real.exp (-c*s) ≤
      Real.exp (-c*d) * Real.exp (-c*r) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hc (sub_nonneg.mpr h)]

theorem quotientGeometry (rho d D L k : ℝ)
    (hD : 0 ≤ D) (hL : 0 < L)
    (visits : (k-1)*L ≤ rho)
    (path : d ≤ rho + k*D) :
    (d-D)*L ≤ rho*(L+D) := by
  have a := mul_le_mul_of_nonneg_right visits hD
  have b := mul_le_mul_of_nonneg_right path (le_of_lt hL)
  nlinarith

#print axioms partitionEnergy
#print axioms gluedFloor
#print axioms twoCoordinateDifference
#print axioms pairRows
#print axioms splitDecay
#print axioms quotientGeometry
end D06PatchMesh153
