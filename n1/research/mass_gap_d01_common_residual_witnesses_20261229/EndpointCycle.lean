import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
Rows §2. Extend smaller boxes by zero on the finite torus.
A product of two or more matrices is needed to close a cycle.
-/
namespace Overlap.Residual

variable {I : Type*} [Fintype I]

def massSq (F : I → I → ℝ) : ℝ := ∑ i, ∑ j, F i j ^ 2

def chainMul (F G : I → I → ℝ) (i j : I) : ℝ := ∑ z, F i z * G z j

theorem mass_nonneg (F : I → I → ℝ) : 0 ≤ massSq F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem chain_bound (F G : I → I → ℝ) :
    massSq (chainMul F G) ≤ massSq F * massSq G := by
  unfold massSq chainMul
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (F i) (fun z => G z j)

theorem close_cycle (F G : I → I → ℝ) :
    (∑ i, chainMul F G i i) ^ 2 ≤ massSq F * massSq G := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (I × I))
    (fun p => F p.1 p.2) (fun p => G p.2 p.1)
  simp only [Fintype.sum_prod_type] at h
  unfold massSq chainMul
  conv_rhs => rhs; rw [Finset.sum_comm]
  exact h

structure Restriction (I : Type*) [Fintype I] where
  A : I → I → ℝ
  w : I → ℝ
  B : ℝ
  B_nonneg : 0 ≤ B
  columns : ∀ j, ∑ i, A i j ^ 2 ≤ B
  weights : ∑ j, w j ^ 2 ≤ 1

def weighted (R : Restriction I) (i j : I) : ℝ := R.A i j * R.w j

theorem leaf_bound (R : Restriction I) (j : I) :
    (∑ i, R.A i j * R.w i) ^ 2 ≤ R.B := by
  have hw : 0 ≤ ∑ i, R.w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => R.A i j) R.w).trans
    ((mul_le_mul (R.columns j) R.weights hw R.B_nonneg).trans_eq (mul_one _))

theorem weighted_bound (R : Restriction I) : massSq (weighted R) ≤ R.B := by
  unfold massSq weighted
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j, R.B * R.w j ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      simp_rw [mul_pow]
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (R.columns j) (sq_nonneg _)
    _ ≤ R.B := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left R.weights R.B_nonneg).trans_eq (mul_one _)

def extendKernel (F : I → I → ℝ) : List (Restriction I) → I → I → ℝ
  | [] => F
  | R :: rs => chainMul (weighted R) (extendKernel F rs)

theorem chain_product (F : I → I → ℝ) (rs : List (Restriction I)) :
    massSq (extendKernel F rs) ≤ (rs.map Restriction.B).prod * massSq F := by
  induction rs with
  | nil => simp [extendKernel]
  | cons R rs ih =>
    simp only [extendKernel, List.map_cons, List.prod_cons, mul_assoc]
    exact (chain_bound _ _).trans
      (mul_le_mul (weighted_bound R) ih (mass_nonneg _) R.B_nonneg)

theorem cycle_bound (R S : Restriction I) (rs : List (Restriction I)) :
    (∑ i, chainMul (weighted R) (extendKernel (weighted S) rs) i i) ^ 2 ≤
      R.B * ((rs.map Restriction.B).prod * S.B) := by
  have h : 0 ≤ (rs.map Restriction.B).prod := by
    induction rs with
    | nil => simp
    | cons T ts ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_nonneg T.B_nonneg ih
  exact (close_cycle _ _).trans (mul_le_mul (weighted_bound R)
    ((chain_product _ rs).trans (mul_le_mul_of_nonneg_left (weighted_bound S) h))
    (mass_nonneg _) R.B_nonneg)

#print axioms Overlap.Residual.massSq
#print axioms Overlap.Residual.chainMul
#print axioms Overlap.Residual.mass_nonneg
#print axioms Overlap.Residual.chain_bound
#print axioms Overlap.Residual.close_cycle
#print axioms Overlap.Residual.Restriction
#print axioms Overlap.Residual.weighted
#print axioms Overlap.Residual.leaf_bound
#print axioms Overlap.Residual.weighted_bound
#print axioms Overlap.Residual.extendKernel
#print axioms Overlap.Residual.chain_product
#print axioms Overlap.Residual.cycle_bound

end Overlap.Residual
