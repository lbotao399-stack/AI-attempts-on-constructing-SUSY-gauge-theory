import XuGap.FiniteIntertwining

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The odd spectral sign transports the bilinear pairing and anticommutation
-/

open XuGap.ActualU1PolaritySpectralU01

variable {I : Type} [Fintype I] [DecidableEq I] (V : Mat I) (d : I → ℝ)

theorem spec_transpose :
    (spec V d)ᵀ = (star V)ᵀ * realDiag d * Vᵀ := by
  rw [spec,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,← mul_assoc]
  rfl

theorem spec_negative : spec V (-d) = -spec V d := by
  unfold spec
  have h : (fun i => ((-d) i:ℂ)) = fun i => -(d i:ℂ) := by ext i; simp
  rw [h,← Matrix.diagonal_neg,mul_neg,neg_mul]

variable (vl : star V * V = 1) (vr : V * star V = 1)
include vl vr

theorem spec_bilinear (B : Mat I) (f : ℝ → ℝ) (h : (spec V d)ᵀ * B = B * spec V d) :
    (spec V (f ∘ d))ᵀ * B = B * spec V (f ∘ d) := by
  rw [spec_transpose] at h ⊢
  have l : (star V)ᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul,vr,Matrix.transpose_one]
  have r : Vᵀ * (star V)ᵀ = 1 := by rw [← Matrix.transpose_mul,vl,Matrix.transpose_one]
  exact (two_frames B V (star V) (star V)ᵀ Vᵀ vr vl l r d d f h.symm).symm

theorem spec_anti (Q : Mat I) (h : spec V d * Q = -(Q * spec V d)) :
    spec V (Real.sign ∘ d) * Q = -(Q * spec V (Real.sign ∘ d)) := by
  have e : Q * spec V d = spec V (-d) * Q := by
    rw [spec_negative,neg_mul,h,neg_neg]
  have he : Q * spec V (Real.sign ∘ d) = spec V (Real.sign ∘ (-d)) * Q :=
    two_frames Q V (star V) V (star V) vr vl vr vl d (-d) Real.sign e
  have neg : Real.sign ∘ (-d) = -(Real.sign ∘ d) := by
    funext i
    simp only [Function.comp_apply,Pi.neg_apply,Real.sign_neg]
  rw [he,neg,spec_negative,neg_mul,neg_neg]

#print axioms XuGap.OriginalMeasure.spec_transpose
#print axioms XuGap.OriginalMeasure.spec_negative
#print axioms XuGap.OriginalMeasure.spec_bilinear
#print axioms XuGap.OriginalMeasure.spec_anti

end XuGap.OriginalMeasure
