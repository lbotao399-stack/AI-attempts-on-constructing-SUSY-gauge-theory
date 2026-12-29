import XuGap.OriginalMarkedComplexGaussian944
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Original actual selected Gaussian covariance is the principal
compression C[I,I], not the corresponding precision block. For
the original full precision Q and its actual inverse C, the
Schur complement after eliminating actual complementary coordinates
is exactly C[I,I]⁻¹. Completing the square uses the same real
shift for all complex β with positive real part. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def originalSchur944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ) (D:Matrix κ κ ℝ) :=
  A-B*D⁻¹*Bᴴ

theorem originalSchurInverse944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hD:D.PosDef) (C:Matrix (ι⊕κ) (ι⊕κ) ℝ)
    (hC:fromBlocks A B Bᴴ D*C=1) :
    originalSchur944 A B D=(C.toBlocks₁₁)⁻¹ := by
  have hc:=hC
  rw [←fromBlocks_toBlocks C,fromBlocks_multiply,←fromBlocks_one] at hc
  have h1:A*C.toBlocks₁₁+B*C.toBlocks₂₁=1:=by
    have h:=congrArg Matrix.toBlocks₁₁ hc
    simpa only [Matrix.toBlocks_fromBlocks₁₁] using h
  have h2:Bᴴ*C.toBlocks₁₁+D*C.toBlocks₂₁=0:=by
    have h:=congrArg Matrix.toBlocks₂₁ hc
    simpa only [Matrix.toBlocks_fromBlocks₂₁] using h
  have h3:C.toBlocks₂₁=-(D⁻¹*Bᴴ*C.toBlocks₁₁):=by
    have h:=congrArg (fun X:Matrix κ ι ℝ=>D⁻¹*X) h2
    change D⁻¹*(Bᴴ*C.toBlocks₁₁+D*C.toBlocks₂₁)=D⁻¹*0 at h
    rw [Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.nonsing_inv_mul D hD.det_pos.ne'.isUnit,Matrix.one_mul,Matrix.mul_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have h4:originalSchur944 A B D*C.toBlocks₁₁=1:=by
    unfold originalSchur944
    rw [Matrix.sub_mul]
    rw [h3,Matrix.mul_neg] at h1
    calc
      _=A*C.toBlocks₁₁-(B*(D⁻¹*Bᴴ*C.toBlocks₁₁)) :=by simp only [Matrix.mul_assoc]
      _=1:=by simpa [sub_eq_add_neg] using h1
  exact (Matrix.inv_eq_left_inv h4).symm

theorem originalSchurPositive944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hD:D.PosDef) (C:Matrix (ι⊕κ) (ι⊕κ) ℝ)
    (hQ:(fromBlocks A B Bᴴ D).PosDef)
    (hC:fromBlocks A B Bᴴ D*C=1) :
    (originalSchur944 A B D).PosDef := by
  have hc:C.PosDef:=by
    rw [←Matrix.inv_eq_right_inv hC]
    exact hQ.inv
  have hp:=originalSelectedCovariancePD944 C hc (Function.Embedding.inl)
  rw [originalSchurInverse944 A B D hD C hC]
  exact hp.inv

omit [DecidableEq ι] in
theorem originalSchurSquare944 (A:Matrix ι ι ℝ) (B:Matrix ι κ ℝ)
    (D:Matrix κ κ ℝ) (hD:D.PosDef) (x:ι→ℝ) (y:κ→ℝ) :
    originalRealQuadratic944 (fromBlocks A B Bᴴ D) (Sum.elim x y) =
      originalRealQuadratic944 (originalSchur944 A B D) x +
      originalRealQuadratic944 D ((D⁻¹*Bᴴ)*ᵥx+y) := by
  letI := hD.isUnit.invertible
  simp only [originalSchur944,originalRealQuadratic944,dotProduct_mulVec]
  exact (schur_complement_eq₂₂ A B x y hD.1).trans (add_comm _ _)

#print axioms originalSchurInverse944
#print axioms originalSchurPositive944
#print axioms originalSchurSquare944
end
end XuGap
