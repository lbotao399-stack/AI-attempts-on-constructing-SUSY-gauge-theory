import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! The literal original local signed same-chirality color singlet
mass insertion is invariant under the real adjoint relative frame.
The two spin slots are multiplied in their original order, and no
commutativity of the fermion algebra is assumed. -/

noncomputable section
open scoped BigOperators Matrix
namespace U07ChargedPair
variable {A : Type*} [Ring A] [Algebra ℝ A]
def pair (x y : Fin 3 → A) : A := ∑ i, x i * y i
def rotate (O : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → A) : Fin 3 → A :=
  fun i => ∑ j, O i j • x j

theorem pair_rotation (O : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Oᵀ * O = 1) (x y : Fin 3 → A) :
    pair (rotate O x) (rotate O y) = pair x y := by
  classical
  have hcol (j k : Fin 3) : (∑ i, O i j * O i k) = if j=k then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j k) hO
  unfold pair rotate
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [smul_mul_smul_comm]
  rw [Finset.sum_comm]
  -- The indices inside are scalar coefficients; x j stays before y k.
  trans ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, (O i j * O i k) • (x j * y k)
  · apply Finset.sum_congr rfl
    intro j hj
    exact Finset.sum_comm
  simp_rw [← Finset.sum_smul, hcol]
  simp

theorem signed_pair_rotation (σ : ℝ) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Oᵀ*O=1) (x y : Fin 3 → A) :
    σ • pair (rotate O x) (rotate O y) = σ • pair x y := by
  rw [pair_rotation O hO]

#print axioms U07ChargedPair.pair_rotation
#print axioms U07ChargedPair.signed_pair_rotation
end U07ChargedPair
