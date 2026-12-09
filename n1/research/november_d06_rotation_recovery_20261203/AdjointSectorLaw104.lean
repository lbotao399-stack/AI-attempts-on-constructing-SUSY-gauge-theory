import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite arithmetic of the constrained quotient and component products,
not a formalization of Haar disintegration or the actual law. -/
namespace AdjointSectorLaw104
open Finset

theorem equalWeightFiber {Z : Type*} (zs : Finset Z) (w : Z → ℝ) (c : ℝ)
    (h : ∀ z ∈ zs, w z = c) : (∑ z ∈ zs, w z) = zs.card * c := by
  calc
    _ = ∑ z ∈ zs, c := Finset.sum_congr rfl h
    _ = _ := by simp

theorem cancelFiberNormalization (D a b : ℝ) (hD : D ≠ 0) (hb : b ≠ 0) :
    (D*a)/(D*b) = a/b := by field_simp

theorem independentProduct {I J : Type*} (i : Finset I) (j : Finset J)
    (w f : I → ℝ) (v g : J → ℝ) :
    (∑ x ∈ i, ∑ y ∈ j, (w x * v y)*(f x*g y)) =
      (∑ x ∈ i, w x*f x)*(∑ y ∈ j, v y*g y) := by
  simp_rw [show ∀ x y, (w x*v y)*(f x*g y)=(w x*f x)*(v y*g y) by intro x y; ring,
    ← Finset.mul_sum, ← Finset.sum_mul]

theorem fixedGlobalPayment (K : ℝ) (hK : 0<K) (h : K<12/5) :
    0 < 24/K-10 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ hK).2
  linarith

theorem jointAngularPayment (K : ℝ) (hK : 0<K) (h : K<24/7) :
    0 < 24/K-7 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ hK).2
  linarith

theorem jointBandPayment (K : ℝ) (hK : 0<K) (h : K<48/17) :
    0 < 24/K-17/2 := by
  apply sub_pos.mpr
  apply (lt_div_iff₀ hK).2
  linarith

#print axioms equalWeightFiber
#print axioms cancelFiberNormalization
#print axioms independentProduct
#print axioms fixedGlobalPayment
#print axioms jointAngularPayment
#print axioms jointBandPayment
end AdjointSectorLaw104
