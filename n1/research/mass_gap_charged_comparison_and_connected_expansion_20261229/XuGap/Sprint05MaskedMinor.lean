import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
A residual cut is bad when every remaining pair stays on the same side.
Inclusion-exclusion over the critical cuts acts on the whole minor.
-/
open Finset Equiv

namespace XuGap.Sprint05

variable {I R V : Type*} [Fintype I] [CommRing R]

def maskedMinor (M : Matrix I I R) (x y : I → V) (D : Finset (V → Bool)) :
    Matrix I I R := Matrix.of fun i j =>
  M i j * ∏ c ∈ D, if c (x i) = c (y j) then 1 else 0

theorem split_indicator (R : Type*) [CommRing R] (x y : I → V) (σ : Perm I)
    (c : V → Bool) :
    (1 : R) - (∏ j : I, if c (x (σ j)) = c (y j) then (1 : R) else 0) =
      if ∃ j : I, c (x (σ j)) ≠ c (y j) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    rw [prod_eq_zero (mem_univ j) (if_neg hj), sub_zero]
  · push_neg at h
    simp [h]

theorem masked_leibniz (M : Matrix I I R) (x y : I → V) (D : Finset (V → Bool))
    (σ : Perm I) :
    (∏ j : I, maskedMinor M x y D (σ j) j) =
      (∏ j : I, M (σ j) j) *
        ∏ c ∈ D, ∏ j : I, if c (x (σ j)) = c (y j) then 1 else 0 := by
  simp only [maskedMinor, Matrix.of_apply, prod_mul_distrib]
  rw [prod_comm (s := univ) (t := D)]

theorem residual_determinant [DecidableEq I] (M : Matrix I I R) (x y : I → V)
    (C : Finset (V → Bool)) :
    (∑ D ∈ C.powerset, (-1 : R) ^ D.card * (maskedMinor M x y D).det) =
      ∑ σ : Perm I, ((Perm.sign σ : ℤ) : R) * (∏ j : I, M (σ j) j) *
        ∏ c ∈ C, if ∃ j : I, c (x (σ j)) ≠ c (y j) then 1 else 0 := by
  classical
  simp only [Matrix.det_apply', mul_sum, masked_leibniz]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp_rw [← split_indicator R x y σ]
  rw [prod_sub, mul_sum]
  refine sum_congr rfl fun D _ => ?_
  simp only [prod_const_one, mul_one]
  ac_rfl

end XuGap.Sprint05

#print axioms XuGap.Sprint05.split_indicator
#print axioms XuGap.Sprint05.masked_leibniz
#print axioms XuGap.Sprint05.residual_determinant
