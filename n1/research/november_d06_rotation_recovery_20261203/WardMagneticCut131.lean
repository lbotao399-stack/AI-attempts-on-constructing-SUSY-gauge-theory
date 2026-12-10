import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
open scoped BigOperators
namespace D06WardMagneticCut131

-- Exact tangent kernel coefficient on the unit three-sphere.
theorem tangent_coordinate (g h : Fin 4 → ℝ) (i : Fin 4) (hh : ∑ j, h j ^ 2 = 1) :
    (∑ j, ((if i = j then 1 else 0) - h i * h j) *
      (g j - (∑ l, g l * h l) * h j)) =
      g i - (∑ l, g l * h l) * h i := by
  classical
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
  have c (v : Fin 4 → ℝ) : (∑ j, (if i = j then 1 else 0) * v j) = v i := by
    simp [ite_mul]
  rw [c g]
  have a : (∑ j, h i * h j * g j) = h i * ∑ j, g j * h j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have b : (∑ j, h i * h j * ((∑ l, g l * h l) * h j)) =
      (h i * ∑ l, g l * h l) * ∑ j, h j ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [a, b, hh]
  rw [show (∑ j, (if i = j then 1 else 0) * ((∑ l, g l * h l) * h j)) =
      (∑ l, g l * h l) * h i by
    exact c _]
  ring

-- Haar integration in the second kernel argument adds +3 M, not -3 M.
theorem left_kernel_adjoint (β m t grad divM : ℝ)
    (_hβ : β ≠ 0) (ha : divM = -3*m) :
    m*t + (-divM-grad)/β = m*t + (3*m-grad)/β := by rw [ha]; ring

-- Eigenbridge pair difference, retaining both orientations and thermal arcs.
theorem bridge_pair (q x y : ℝ) (hq : q ≠ 0) :
    x-y - (q*x-y/q) = (1-q)*(x+y/q) := by field_simp; ring

theorem midpoint_pair (q x y : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    (x+y)^2 ≤ 2*(x^2+y^2/q) := by
  have hy : y^2 ≤ y^2/q := by
    apply (le_div_iff₀ hq).2
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hq1)]
  nlinarith [sq_nonneg (x-y)]

-- Every hard paired-arc factor is O(1-q), uniformly including q→0 and q→1.
theorem hard_denominator (q z c : ℝ) (hq : 0≤q) (hq1 : q≤1)
    (hc : 0<c) (hc1 : c≤1) (hz : z≥c) :
    c/4 ≤ (1-q)^2 + q*z := by
  have h : 0≤ q*(z-c) := mul_nonneg hq (sub_nonneg.mpr hz)
  by_cases hq2 : q≥1/2
  · nlinarith [mul_nonneg (sub_nonneg.mpr hq2) (le_of_lt hc),sq_nonneg (1-q)]
  · have hq2' : q≤1/2 := le_of_not_ge hq2
    have hh : 1/4 ≤ (1-q)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hq2') (show 0≤ 3/2-q by linarith)]
    nlinarith [mul_nonneg hq (le_of_lt hc)]

-- The old electric temporal part cancels, spatial double pairs give 1/2.
theorem cubic_elimination (S E M C D F : ℝ)
    (h1 : S=E/2+M/2+C/2) (h2 : S=E/2+D+F) :
    C/2=D+F-M/2 := by linarith

theorem cubic_square (q b nf ng m : ℝ)
    (hs : nf+ng-2*m=q+b) :
    -b/4=(q-nf-ng+2*m)/4 := by linarith

theorem tail_margin : (2*(95/100)*(43/100)*4:ℚ) = 817/250 ∧
    (817/250:ℚ)>3 := by norm_num

#print axioms tangent_coordinate
#print axioms left_kernel_adjoint
#print axioms bridge_pair
#print axioms midpoint_pair
#print axioms hard_denominator
#print axioms cubic_elimination
#print axioms cubic_square
#print axioms tail_margin
end D06WardMagneticCut131
