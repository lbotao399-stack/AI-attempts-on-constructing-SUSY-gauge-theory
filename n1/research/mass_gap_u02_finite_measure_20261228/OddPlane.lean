import XuGap.SpectralOdd

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The odd sign on the nonzero spectrum and its missing projector
-/

open XuGap.ActualU1PolaritySpectralU01

variable {I : Type} [Fintype I] [DecidableEq I]

structure OddPlane (H Q B S P : Mat I) : Prop where
  kernel : ZeroProjection H P
  symmetric : Sᵀ * B = B * S
  comm : S * H = H * S
  anti : S * Q = -(Q * S)
  square : S * S = 1-P
  zero : S * P = 0
  other : P * S = 0

theorem sign_square (x : ℝ) : Real.sign x * Real.sign x = x * x⁻¹ := by
  by_cases h : x = 0
  · rw [h,Real.sign_zero,zero_mul,zero_mul]
  rw [mul_inv_cancel₀ h]
  rcases Real.sign_apply_eq_of_ne_zero _ h with e|e <;> rw [e] <;> norm_num

theorem sign_cube (x : ℝ) : Real.sign x * Real.sign x * Real.sign x = Real.sign x := by
  rw [sign_square]
  by_cases h : x = 0
  · simp [h]
  rw [mul_inv_cancel₀ h,one_mul]

theorem odd_plane [Nonempty I] {H Q : Mat I} (a : Axial H Q)
    (B : Mat I) (b : Hᵀ * B = B * H) : ∃ S P, OddPlane H Q B S P := by
  have hH : H.IsHermitian := a.herm
  let V := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  let t := Real.sign ∘ d
  let G := spec V.val (fun i => (d i)⁻¹)
  let S := spec V.val t
  have eq : H = spec V.val d := hH.spectral_theorem
  have mul := spec_mul V.val V.property.1
  have hg : H * G = G * H := by rw [eq]; unfold G; rw [mul,mul,mul_comm d]
  have sq : S * S = H * G := by
    rw [eq]
    unfold S G
    rw [mul,mul,show t*t = d*(fun i => (d i)⁻¹) from funext (fun i => sign_square (d i))]
  have hgh : H * G * H = H := by
    rw [eq]
    unfold G
    rw [mul,mul,show d*(fun i => (d i)⁻¹)*d = d by funext i; simp]
  have sss : S * S * S = S := by
    unfold S
    rw [mul,mul,show t*t*t = t from funext (fun i => sign_cube (d i))]
  let P := 1-S*S
  have hl : P * H = 0 := by rw [show P = 1-H*G by rw [← sq],sub_mul,one_mul,hgh,sub_self]
  have hp : P * S = 0 := by rw [show P = 1-S*S from rfl,sub_mul,one_mul,sss,sub_self]
  have hr : H * P = 0 := by
    rw [show P = 1-H*G by rw [← sq],mul_sub,mul_one,hg,← mul_assoc,hgh,sub_self]
  have hpp : P * P = P := by
    change P * (1-S*S) = P
    rw [mul_sub,mul_one,← mul_assoc,hp,zero_mul,sub_zero]
  have hs : 1-P = S*S := sub_sub_cancel _ _
  refine ⟨S,P,⟨hpp,hl,hr,G,hs.trans sq,hg⟩,?_,?_,?_,hs.symm,?_,hp⟩
  · rw [eq] at b
    exact spec_bilinear _ _ V.property.1 V.property.2 B Real.sign b
  · rw [eq]
    unfold S
    rw [mul,mul,mul_comm t]
  · have k := a.anti
    rw [eq] at k
    exact spec_anti _ _ V.property.1 V.property.2 Q k
  · unfold P
    rw [mul_sub,mul_one,← mul_assoc,sss,sub_self]

#print axioms XuGap.OriginalMeasure.sign_square
#print axioms XuGap.OriginalMeasure.sign_cube
#print axioms XuGap.OriginalMeasure.odd_plane

end XuGap.OriginalMeasure
