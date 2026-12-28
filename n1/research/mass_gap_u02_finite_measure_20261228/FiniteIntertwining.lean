import XuGap.AxialKernel
import Mathlib.Data.Real.Sign

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Finite spectral calculus across two different frames
-/

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def realDiag (d : I → ℝ) : M := Matrix.diagonal (fun i => (d i:ℂ))

theorem diag_transfer (X : M) (d e : I → ℝ) (f : ℝ → ℝ)
    (h : X * realDiag d = realDiag e * X) :
    X * realDiag (f ∘ d) = realDiag (f ∘ e) * X := by
  ext i j
  have t := congrArg (fun A : M => A i j) h
  simp only [realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,Function.comp_apply] at t ⊢
  by_cases b : X i j = 0
  · rw [b,mul_zero,zero_mul]
  rw [mul_comm (e i:ℂ)] at t
  have r := Complex.ofReal_inj.mp (mul_left_cancel₀ b t)
  rw [r,mul_comm]

theorem frame_transport (X V W Y Z A B : M)
    (v : V*W = 1) (w : W*V = 1) (y : Y*Z = 1) (z : Z*Y = 1) :
    X * (V*A*W) = Y*B*Z * X ↔ (Z*X*V) * A = B * (Z*X*V) := by
  constructor
  · intro h
    calc
      _ = Z * (X * (V*A*W)) * V := by simp only [mul_assoc,w,mul_one]
      _ = B * (Z*X*V) := by
        rw [h]
        simp only [← mul_assoc,z,one_mul]
  · intro h
    calc
      _ = Y * ((Z*X*V) * A) * W := by simp only [← mul_assoc,y,one_mul]
      _ = Y*B*Z * X := by
        rw [h]
        simp only [mul_assoc,v,mul_one]

theorem two_frames (X V W Y Z : M)
    (v : V*W = 1) (w : W*V = 1) (y : Y*Z = 1) (z : Z*Y = 1)
    (d e : I → ℝ) (f : ℝ → ℝ)
    (h : X * (V*realDiag d*W) = Y*realDiag e*Z * X) :
    X * (V*realDiag (f ∘ d)*W) = Y*realDiag (f ∘ e)*Z * X :=
  (frame_transport X V W Y Z _ _ v w y z).mpr
    (diag_transfer _ _ _ f ((frame_transport X V W Y Z _ _ v w y z).mp h))

#print axioms XuGap.OriginalMeasure.diag_transfer
#print axioms XuGap.OriginalMeasure.frame_transport
#print axioms XuGap.OriginalMeasure.two_frames

end XuGap.OriginalMeasure
