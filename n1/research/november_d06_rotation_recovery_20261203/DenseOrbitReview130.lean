import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace D06DenseOrbitReview130

/-- Exact adjoint defect is bounded by the same fundamental defect, independent of center branch. -/
theorem adjointDefectBound (c : ℝ) :
    ((4 : ℝ)/3) * (1-c^2) ≤ ((8 : ℝ)/3) * (1-c) := by
  nlinarith [sq_nonneg (1-c)]

/-- Full fixed-tree PW roster exponent after the true Haar normalization price. -/
theorem freeRosterExponent (V A L M : ℤ) (hL : L = 2*V+1) (hM : M = 2*V-2*A) :
    3*(L-M)-L = 2*(-V+3*A+1) := by
  omega

/-- A whole orbit has no larger probability than its cardinality times a roster cap. -/
theorem orbitMassCap {ι : Type*} (O : Finset ι) (p : ι → ℝ) (B : ℝ)
    (hp : ∀ i ∈ O, p i ≤ B) :
    ∑ i ∈ O, p i ≤ (O.card : ℝ)*B := by
  calc
    ∑ i ∈ O, p i ≤ ∑ _i ∈ O, B := Finset.sum_le_sum hp
    _ = (O.card : ℝ)*B := by simp [nsmul_eq_mul]

/-- A list of complete orbit blocks has the same linear probability price. -/
theorem orbitListCap {ι : Type*} (R : Finset ι) (p : ι → ℝ) (B V : ℝ)
    (hp : ∀ i ∈ R, p i ≤ V*B) :
    ∑ i ∈ R, p i ≤ (R.card : ℝ)*V*B := by
  calc
    ∑ i ∈ R, p i ≤ (R.card : ℝ)*(V*B) := orbitMassCap R p (V*B) hp
    _ = (R.card : ℝ)*V*B := by ring

/-- Conditional positive sector restriction costs exactly the probability of that sector. -/
theorem conditionalCap (p w B : ℝ) (hw : 0 < w) (hp : p ≤ B) :
    p/w ≤ B/w := by
  exact div_le_div_of_nonneg_right hp hw.le

/-- Noncommuting list leakage price after bounding three Hilbert--Schmidt terms. -/
theorem listLeakage (v a b c : ℝ) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : v ≤ a+b+c) :
    v^2 ≤ (a+b+c)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+b+c+v by linarith)]

/-- Exact two-outcome lower entropy charge, using only scalar signs of the omitted log term. -/
theorem entropyPrice (p logq h omitted : ℝ) (hneg : omitted ≥ 0) :
    p*(-logq)-h+omitted ≥ p*(-logq)-h := by linarith

#print axioms adjointDefectBound
#print axioms freeRosterExponent
#print axioms orbitMassCap
#print axioms orbitListCap
#print axioms conditionalCap
#print axioms listLeakage
#print axioms entropyPrice
end D06DenseOrbitReview130
