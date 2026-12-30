import ChargedCompact

/-! A test-vector bound for the exact half-overlap. No asymptotic
statement or polar differentiation enters this finite estimate. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem sign_residual_le (A : Op I) (h : Safe A) :
    star (polarity A - A) * (polarity A - A) ≤
      star (A*A - 1) * (A*A - 1) := by
  rw [star_sub,h.polar_star.star_eq,h.self.star_eq,star_sub,star_mul,h.self.star_eq,star_one]
  obtain ⟨U,d,rfl⟩ := spectral_exists A h.self
  rw [polarity_spectral U d h,← spectral_one U,spectral_sub,spectral_mul,spectral_mul,
    spectral_sub,spectral_mul,spectral_le]
  intro i
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply,signRoles]
  split
  · rename_i hi
    nlinarith [mul_nonneg (sq_nonneg (1 - d i)) hi.le,
      mul_nonneg (sq_nonneg (1 - d i)) (sq_nonneg (d i))]
  rename_i hi
  nlinarith [mul_nonneg (sq_nonneg (-1 - d i)) (neg_nonneg.mpr (le_of_not_gt hi)),
    mul_nonneg (sq_nonneg (-1 - d i)) (sq_nonneg (d i))]

def PreservesPairing (J : (I → ℂ) →ₗ[ℂ] H) :=
  ∀ x y, inner ℂ (J x) (J y) = star x ⬝ᵥ y

open scoped ComplexOrder in
omit [Nonempty I] [DecidableEq I] in
theorem pairing_inj (J : (I → ℂ) →ₗ[ℂ] H) (h : PreservesPairing J) :
    Function.Injective J := by
  intro x y eq
  have q := h (x-y) (x-y)
  rw [map_sub,eq,sub_self,inner_zero_left] at q
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp q.symm)

omit [Nonempty I] [DecidableEq I] in
theorem pairing_gram (J : (I → ℂ) →ₗ[ℂ] H) (h : PreservesPairing J)
    (A B : Op I) (le : star A * A ≤ star B * B) (v : I → ℂ) :
    ‖J (A *ᵥ v)‖ ≤ ‖J (B *ᵥ v)‖ := by
  have m := ((Matrix.le_iff.mp le).re_dotProduct_nonneg v)
  rw [Matrix.sub_mulVec,dotProduct_sub,map_sub,sub_nonneg] at m
  simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ (_ᴴ),
    Matrix.star_eq_conjTranspose,Matrix.vecMul_conjTranspose,star_star] at m
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, @InnerProductSpace.norm_sq_eq_re_inner ℂ,h,h]
  exact m

theorem half_defect (W : WilsonFrame I) (h : Safe W.H) :
    star W.overlap + star W.overlap =
      (1 + star W.H0) + (polarity W.H - W.H) * W.chir := by
  have a : W.H * W.chir = star W.H0 := by
    rw [← h.self.star_eq,WilsonFrame.H,star_mul,W.chirSA.star_eq,mul_assoc,W.chirSq,mul_one]
  rw [WilsonFrame.overlap,star_smul,star_add,star_one,star_mul,h.polar_star.star_eq,
    W.chirSA.star_eq,star_trivial,sub_mul,a]
  module

theorem half_residual (J : (I → ℂ) →ₗ[ℂ] H) (pair : PreservesPairing J)
    (W : WilsonFrame I) (h : Safe W.H) (v : I → ℂ) :
    ‖J (((star W.overlap + star W.overlap) - (1 + star W.H0)) *ᵥ v)‖ ≤
      ‖J ((W.H * W.H - 1) *ᵥ (W.chir *ᵥ v))‖ := by
  rw [half_defect W h,add_sub_cancel_left,← Matrix.mulVec_mulVec]
  exact pairing_gram J pair _ _ (sign_residual_le W.H h) _

omit [Nonempty I] in
theorem tested_zero (J : (I → ℂ) →ₗ[ℂ] H) (pair : PreservesPairing J)
    (W : WilsonFrame I) (v u : I → ℂ) (zero : W.overlap *ᵥ u = 0) :
    inner ℂ (J ((star W.overlap + star W.overlap) *ᵥ v)) (J u) = 0 := by
  rw [pair,Matrix.star_mulVec,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose,← Matrix.dotProduct_mulVec,Matrix.add_mulVec,zero,
    add_zero,dotProduct_zero]

#print axioms sign_residual_le
#print axioms pairing_inj
#print axioms pairing_gram
#print axioms half_defect
#print axioms half_residual
#print axioms tested_zero
end Actual1655.EvenFlux
