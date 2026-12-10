import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

namespace D06R129SoftResidual
open Finset

/-- A counting-function change bounded by r costs at most r times the total
nonnegative mass of all monotone spectral increments. -/
theorem countingTrace {ι : Type*} [Fintype ι] (w Δ : ι → ℝ) (r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hΔ : ∀ i, |Δ i| ≤ r) :
    |∑ i, w i * Δ i| ≤ (∑ i, w i) * r := by
  calc
    _ ≤ ∑ i, |w i * Δ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * r := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hΔ i) (hw i)
    _ = _ := by rw [Finset.sum_mul]

/-- Both full compact-polynomial errors must be paid, not just one.
    The monotone approximation controls the relative log density. -/
theorem twoFullErrors (x y u v c eps : ℝ) (hx : |x-u| ≤ eps)
    (hy : |y-v| ≤ eps) (hu : |u-v| ≤ c) : |x-y| ≤ c+2*eps := by
  rw [abs_le] at *
  constructor <;> linarith

/-- Proof by endpoint support; no claim about the norm of the edit is needed. -/
theorem boundarySplit {A : Type*} [Ring A] (P E : A)
    (hs : (1-P)*E*(1-P)=0) : E=P*E+(1-P)*E*P := by
  calc
    E = P*E+(1-P)*E*P+(1-P)*E*(1-P) := by noncomm_ring
    _ = _ := by rw [hs, add_zero]

/-- Ordered Gram edit of the native operator, valid before taking ranks. -/
theorem gramEdit {A : Type*} [Ring A] (d e dstar estar : A) :
    dstar*d-estar*e=dstar*(d-e)+(dstar-estar)*e := by noncomm_ring

/-- Full variance for two genuinely independent posterior redraws, real
quadrature; add for cos/sin. -/
theorem redrawVariance {ι : Type*} [Fintype ι] (p f : ι → ℝ)
    (hp : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i * p j * (f i-f j)^2) =
      2*((∑ i, p i * f i^2)-(∑ i, p i * f i)^2) := by
  have hx : ∀ i j, p i*p j*(f i-f j)^2 =
      (p i*f i^2)*p j - 2*(p i*f i)*(p j*f j) + p i*(p j*f j^2) := by
    intro i j
    ring
  simp_rw [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, mul_one]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hp, one_mul]
  ring

theorem redrawLoss (e n h v : ℝ)
    (hvar : v=2*(e-h)) (hinfo : n≤h) : v≤2*(e-n) := by linarith

/-- If two positive weights are mutually comparable, both true posterior
bits have the displayed lower mass. -/
theorem posteriorFloor (p q K : ℝ) (hp : 0<p) (hq : 0<q) (hK : 0≤K)
    (hc : q≤K*p) : 1/(1+K) ≤ p/(p+q) := by
  apply (div_le_div_iff₀ (by positivity : 0<1+K) (by positivity : 0<p+q)).mpr
  nlinarith

/-- The shell gauge cost is quadratic in s from chart sizes times cubic area. -/
theorem shellCost (s δ β C : ℝ) : (C*s^3)*β*((s*δ)^2)=C*β*s^5*δ^2 := by ring

/-- Half the sampled boxes good, plus a one-half Chernoff buffer. -/
theorem enoughExactFlips (good n a : ℝ) (ha : 0≤a) (hg : n/2≤good) :
    n*a/4≤good*a/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hg) ha]

#print axioms countingTrace
#print axioms twoFullErrors
#print axioms boundarySplit
#print axioms gramEdit
#print axioms redrawVariance
#print axioms redrawLoss
#print axioms posteriorFloor
#print axioms shellCost
#print axioms enoughExactFlips
end D06R129SoftResidual
