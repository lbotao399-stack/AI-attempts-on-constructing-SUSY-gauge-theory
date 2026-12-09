import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite parts of R103 projected thermal contact matching. No theorem here
asserts the Pfaffian or Green input estimates. -/
namespace D06ProjectedContact
open Finset Matrix

/-- Two off-diagonal relative source factors give a symmetrized single
one-body insertion. This is a ring identity before charge transpose. -/
theorem symmetricProduct {R : Type*} [Ring R] (S P Q B : R) (h : S*S=B) :
    (S*P*S)*(S*Q*S)+(S*Q*S)*(S*P*S) = S*(P*B*Q+Q*B*P)*S := by
  rw [← h]
  noncomm_ring

/-- With (positive) B^-1/2 symmetrization and charge transpose, the two
products give the transpose of the symmetric offdiagonal variation. -/
theorem transposeContact {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (S P Q B : Matrix n n R) (h : S*S=B) :
    (S*P*S)ᵀ*(S*Q*S)ᵀ+(S*Q*S)ᵀ*(S*P*S)ᵀ =
      (S*(P*B*Q+Q*B*P)*S)ᵀ := by
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_add]
  congr 1
  have := symmetricProduct S Q P B h
  simpa [add_comm] using this

/-- Dominant-direction partition: if every axis gets the same signed total
and the total test has zero constant moment, each constant vanishes. -/
theorem partitionConstant {Q : Type*} (qs : Finset Q) (w : Q → ℝ)
    (α : Fin 4 → Q → ℝ) (hpart : ∀ q ∈ qs, ∑ i : Fin 4, α i q = 1)
    (heq : ∀ i : Fin 4, (∑ q ∈ qs, α i q*w q) = (∑ q ∈ qs, α 0 q*w q))
    (hw : ∑ q ∈ qs, w q = 0) : ∀ i : Fin 4, ∑ q ∈ qs, α i q*w q = 0 := by
  have htot : (∑ i : Fin 4, ∑ q ∈ qs, α i q*w q) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rw [← hw]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hpart q hq, one_mul]
  simp_rw [heq] at htot
  simp at htot
  intro i
  have hz : (∑ q ∈ qs, α 0 q*w q)=0 := by linarith
  rw [heq i, hz]

/-- The projected Fourier constant mismatch is harmless exactly, even
when the constants depend on the axis. -/
theorem constantCancellation {Q I : Type*} (qs : Finset Q) (axes : Finset I)
    (w : I → Q → ℝ) (k : I → ℝ)
    (h : ∀ i ∈ axes, ∑ q ∈ qs, w i q = 0) :
    ∑ i ∈ axes, ∑ q ∈ qs, w i q*k i = 0 := by
  simp_rw [← Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  rw [h i hi, zero_mul]

/-- Physical price of a true contact difference with two powers of the
centered momentum. Inputs wf and wt are already actual grid bounds. -/
theorem angularPrice (a e w2 w0 C D : ℝ) (ha : 0 < a) (he : 0 ≤ e)
    (hD : 0 ≤ D) (h2 : w2 ≤ C*a^2) (h0 : w0 ≤ C) :
    a^(-2:ℤ)*(e*w2+D*w0) ≤ C*e+C*D/a^2 := by
  have hp : 0 < a^2 := by positivity
  have h1 : e*w2+D*w0 ≤ e*(C*a^2)+D*C := by
    exact add_le_add (mul_le_mul_of_nonneg_left h2 he) (mul_le_mul_of_nonneg_left h0 hD)
  rw [zpow_neg, zpow_ofNat]
  have hs : (a^2)⁻¹*(e*(C*a^2)+D*C) = C*e+C*D/a^2 := by
    field_simp
  rw [← hs]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hp.le)

#print axioms symmetricProduct
#print axioms transposeContact
#print axioms partitionConstant
#print axioms constantCancellation
#print axioms angularPrice
end D06ProjectedContact
