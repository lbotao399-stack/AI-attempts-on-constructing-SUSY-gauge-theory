import GroupedPaths.OwnerOutputs
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The resolved rectangular inverse agrees identically with the original Gram formula. The two-sided proof supplies nonsingularity even when the formula is used for measurable evaluation. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω I J : Type} {α : ℝ} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open scoped ComplexOrder
open Matrix
variable {P : Ω → Matrix I I ℂ} {A : Ω → Matrix J I ℂ} {C : Ω → Matrix I J ℂ}
    (k : Resolves P A C)

include k in
omit [DecidableEq I] in
theorem Resolves.gram (x : Ω) : IsUnit ((A x * (A x)ᴴ).det) := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v h
  have hz : (((A x)ᴴ)ᴴ * (A x)ᴴ) *ᵥ (u-v) = 0 := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_sub, h, sub_self]
  have d := (Matrix.conjTranspose_mul_self_mulVec_eq_zero _ _).mp hz
  have m := congrArg (fun y => (C x)ᴴ *ᵥ y) d
  change (C x)ᴴ *ᵥ ((A x)ᴴ *ᵥ (u-v)) = (C x)ᴴ *ᵥ 0 at m
  rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, k.right,
    Matrix.conjTranspose_one, Matrix.one_mulVec, Matrix.mulVec_zero] at m
  exact sub_eq_zero.mp m

include k in
omit [DecidableEq I] in
theorem Resolves.original (x : Ω) :
    C x = P x * (A x)ᴴ * (A x * (A x)ᴴ)⁻¹ := by
  rw [← k.left x, Matrix.mul_assoc (C x) (A x), Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (k.gram x),
    Matrix.mul_one]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Resolves.gram
#print axioms XuGap.GroupedPaths.Resolves.original
