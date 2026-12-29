import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
The two left derivatives in Bilinear (7) have already put each field
in field order. Here the odd external labels are moved to the left.
The raw label is a column of the very same retained output.
-/
namespace XuGap.Sprint14

section Order
variable {A : Type*} [Ring A]

/-- Neither the two open field slots nor their values have to commute. -/
theorem splitOrder (p q u v w z : A)
    (pp : p * p = 0) (qq : q * q = 0) (qp : q * p = -(p * q))
    (up : u * p = -(p * u)) (uq : u * q = -(q * u))
    (vp : v * p = -(p * v)) (vq : v * q = -(q * v)) :
    (p * u + q * v) * (p * w + q * z) = (p * q) * (v * w - u * z) := by
  simp only [add_mul, mul_add, mul_assoc]
  rw [← mul_assoc u p w, up, ← mul_assoc u q z, uq,
      ← mul_assoc v p w, vp, ← mul_assoc v q z, vq]
  simp only [neg_mul, mul_neg, ← mul_assoc, pp, qq, qp, zero_mul, neg_zero, zero_add,
    add_zero, neg_neg, mul_sub]
  noncomm_ring

/-- Subtract the two proper sublists, keeping each original complement.
The expression on the left lists just the assignments of two external labels. -/
theorem sublistRemainder (p q u v w z r s b c : A)
    (pp : p * p = 0) (qq : q * q = 0) (qp : q * p = -(p * q))
    (up : u * p = -(p * u)) (uq : u * q = -(q * u))
    (vp : v * p = -(p * v)) (vq : v * q = -(q * v)) :
    (p*q*(r*c) + p*q*(s*b) + (p*u + q*v)*(p*w + q*z))
      - p*q*(r*c + s*b) = p*q*(v*w - u*z) := by
  rw [splitOrder p q u v w z pp qq qp up uq vp vq, mul_add (p*q) (r*c)]
  noncomm_ring

/-- At mask η₁η₂ξ₁ξ₂ the subtraction has an exact inverse. -/
theorem restoreContact (t y : A) (ht : t * t = 0) :
    (1 + t) * ((1 - t) * y) = y ∧ (1 - t) * ((1 + t) * y) = y := by
  constructor <;> simp [← mul_assoc, add_mul, sub_mul, mul_sub, mul_add, ht]

/-- Skew transpose and odd interchange reinforce one another. This proves the
factor two before applying the field's numerical half. -/
theorem mixedTwice {ι : Type*} [Fintype ι] (e q : ι → A) (W : ι → ι → A)
    (skew : ∀ i j, W j i = -W i j) (odd : ∀ i j, q j * e i = -(e i * q j)) :
    (∑ i, ∑ j, W i j * (e i * q j)) + (∑ i, ∑ j, W i j * (q i * e j)) =
      2 * (∑ i, ∑ j, W i j * (e i * q j)) := by
  rw [two_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [skew i j, odd i j, neg_mul_neg]

end Order

open Matrix

/-- Fine-to-output direction is explicit. F has local rows, K is the
charge inverse, W is the unscaled profile times the physical skew matrix.
B has coarse outputs as rows. Everything may depend on the same history. -/
theorem rawRegister {ι ρ τ R : Type*} [Fintype ι] [CommRing R]
    (a : R) (F : Matrix ρ ι R) (K W : Matrix ι ι R) (B : Matrix τ ι R) :
    (K * Fᵀ)ᵀ * (a • W) * (K * Bᵀ) = a • ((F * Kᵀ * W) * K * Bᵀ) := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc]

end XuGap.Sprint14

#print axioms XuGap.Sprint14.splitOrder
#print axioms XuGap.Sprint14.sublistRemainder
#print axioms XuGap.Sprint14.restoreContact
#print axioms XuGap.Sprint14.mixedTwice
#print axioms XuGap.Sprint14.rawRegister
