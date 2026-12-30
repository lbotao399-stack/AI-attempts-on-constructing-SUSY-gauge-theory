import RawContact
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Real entrywise matrix exponential and product derivative receiver for exact
Paper.chiralRotation. No author module imported until the actual adapter. -/
namespace PaperContactDonor
open Matrix Complex
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n : Type*} [Fintype n]

theorem entry_mul_deriv (A B : ℝ → Matrix n n ℂ) (A' B' : Matrix n n ℂ)
    (t : ℝ)
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (B' i j) t)
    (i j : n) :
    HasDerivAt (fun s => (A s * B s) i j)
      ((A' * B t + A t * B') i j) t := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro k hk
  exact (hA i k).mul (hB k j)

variable [DecidableEq n]

theorem exp_entry_deriv_zero (A : Matrix n n ℂ) (i j : n) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • A)) i j) (A i j) 0 := by
  letI : NormedAlgebra ℝ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  let l : Matrix n n ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun B => B i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let L : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap l
  have h := hasDerivAt_exp_smul_const A (0 : ℝ)
  have h' : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) A 0 := by
    simpa using h
  exact L.hasFDerivAt.comp_hasDerivAt 0 h'

theorem axial_rotation_entry_deriv_zero (A : Matrix n n ℂ) (i j : n) :
    HasDerivAt
      (fun s : ℝ => (NormedSpace.exp ((Complex.I * (s : ℂ)) • A)) i j)
      ((Complex.I • A) i j) 0 := by
  have h := exp_entry_deriv_zero (Complex.I • A) i j
  have he : (fun s : ℝ => (NormedSpace.exp ((Complex.I * (s : ℂ)) • A)) i j) =
      (fun s : ℝ => (NormedSpace.exp (s • (Complex.I • A))) i j) := by
    funext s
    have hsmul : (Complex.I * (s : ℂ)) • A = s • (Complex.I • A) := by
      ext p q
      simp [Complex.real_smul]
      ring
    rw [hsmul]
  rw [he]
  exact h

end
#print axioms entry_mul_deriv
#print axioms exp_entry_deriv_zero
#print axioms axial_rotation_entry_deriv_zero
end PaperContactDonor

