import Mathlib

/-!
# The exact orthogonal projector onto the zero modes

Use a basis of the kernel for the factorization. No choice of
eigenvectors on neighbouring configurations is involved.
-/

noncomputable section
open Filter Topology Matrix Module
open scoped ComplexConjugate
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] {D : Matrix I I ℂ}

def nullity (D : Matrix I I ℂ) := finrank ℂ (LinearMap.ker D.mulVecLin)

def frame (D : Matrix I I ℂ) : Matrix I (Fin (nullity D)) ℂ :=
  Matrix.toLin'.symm ((LinearMap.ker D.mulVecLin).subtype ∘ₗ
    (finBasis ℂ (LinearMap.ker D.mulVecLin)).equivFun.symm.toLinearMap)

theorem frame_mul (D : Matrix I I ℂ) (x : Fin (nullity D) → ℂ) :
    frame D *ᵥ x = ((finBasis ℂ (LinearMap.ker D.mulVecLin)).equivFun.symm x).val := by
  rw [← Matrix.toLin'_apply,frame,LinearEquiv.apply_symm_apply]
  rfl

theorem frame_injective (D : Matrix I I ℂ) : Function.Injective (frame D).mulVec := by
  intro x y h
  rw [frame_mul,frame_mul] at h
  exact (finBasis ℂ (LinearMap.ker D.mulVecLin)).equivFun.symm.injective (Subtype.ext h)

theorem frame_spans (x : I → ℂ) : D *ᵥ x = 0 ↔ ∃ y, frame D *ᵥ y = x := by
  constructor
  · intro h
    let z : LinearMap.ker D.mulVecLin := ⟨x,h⟩
    exact ⟨(finBasis ℂ _).equivFun z,by rw [frame_mul,LinearEquiv.symm_apply_apply]⟩
  rintro ⟨y,rfl⟩
  rw [frame_mul]
  exact ((finBasis ℂ (LinearMap.ker D.mulVecLin)).equivFun.symm y).property

open scoped ComplexOrder in
theorem gram_unit (D : Matrix I I ℂ) :
    IsUnit ((frame D)ᴴ * frame D).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective ((frame D)ᴴ * frame D).mulVecLin
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_conjTranspose_mul_self,LinearMap.ker_eq_bot]
  exact frame_injective D

def dual (D : Matrix I I ℂ) := ((frame D)ᴴ * frame D)⁻¹ * (frame D)ᴴ

def zeroProjection (D : Matrix I I ℂ) := frame D * dual D

theorem dual_frame (D : Matrix I I ℂ) : dual D * frame D = 1 := by
  rw [dual,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (gram_unit D)]

theorem projection_star (D : Matrix I I ℂ) : (zeroProjection D)ᴴ = zeroProjection D := by
  simp only [zeroProjection,dual,conjTranspose_mul,conjTranspose_nonsing_inv,
    conjTranspose_conjTranspose,Matrix.mul_assoc]

end ExactContacts.Marked
