import XuGap.AxialPlane
import XuGap.FlatKernel

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Spectral complement and chirality at the endpoints
-/

open XuGap.ActualU1PolaritySpectralU01
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {H Q : Matrix I I ℂ}

theorem commuting_inverse [Nonempty I] (h : star H = H) :
    ∃ G : Matrix I I ℂ, H * G = G * H ∧ H * G * H = H := by
  have hH : H.IsHermitian := h
  let V := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  let t := fun i => (d i)⁻¹
  have eq : H = spec V.val d := hH.spectral_theorem
  have real : d*t*d = d := by
    funext i
    simp [t]
  refine ⟨spec V.val t,?_,?_⟩
  · rw [eq,spec_mul _ V.property.1,spec_mul _ V.property.1,mul_comm d]
  · rw [eq,spec_mul _ V.property.1,spec_mul _ V.property.1,real]

theorem Axial.fixed_vector (a : Axial H Q) (v : I → ℂ) (hv : Q *ᵥ v = v) :
    H *ᵥ v = 0 := by
  have t := congrArg (fun A : Matrix I I ℂ => A *ᵥ v) a.circle
  simp only [Matrix.add_mulVec,← Matrix.mulVec_mulVec,hv,Matrix.one_mulVec,add_eq_right] at t
  apply dotProduct_star_self_eq_zero.mp
  rw [← gram_pair H H,a.herm,← Matrix.mulVec_mulVec,t,dotProduct_zero]

omit [DecidableEq I] in
theorem hermitian_zero (A : Matrix I I ℂ) (h : star A = A)
    (v : I → ℂ) (hv : A *ᵥ (A *ᵥ v) = 0) : A *ᵥ v = 0 := by
  apply dotProduct_star_self_eq_zero.mp
  rw [← gram_pair A A,h,← Matrix.mulVec_mulVec,hv,dotProduct_zero]

structure ZeroProjection (H P : Matrix I I ℂ) : Prop where
  idempotent : P * P = P
  left : P * H = 0
  right : H * P = 0
  witness : ∃ G : Matrix I I ℂ, 1-P = H*G ∧ H*G = G*H

theorem projection_exists [Nonempty I] (h : star H = H) : ∃ P, ZeroProjection H P := by
  obtain ⟨G,e,t⟩ := commuting_inverse h
  let P := 1 - H*G
  have hl : P*H = 0 := by unfold P; rw [sub_mul,one_mul,t,sub_self]
  have hr : H*P = 0 := by
    unfold P
    rw [mul_sub,mul_one, e,← mul_assoc,t,sub_self]
  refine ⟨P,?_,hl,hr,G,sub_sub_cancel _ _,e⟩
  change P * (1-H*G) = P
  rw [mul_sub,mul_one,← mul_assoc,hl,zero_mul,sub_zero]

#print axioms XuGap.OriginalMeasure.commuting_inverse
#print axioms XuGap.OriginalMeasure.Axial.fixed_vector
#print axioms XuGap.OriginalMeasure.hermitian_zero
#print axioms XuGap.OriginalMeasure.projection_exists

end XuGap.OriginalMeasure
