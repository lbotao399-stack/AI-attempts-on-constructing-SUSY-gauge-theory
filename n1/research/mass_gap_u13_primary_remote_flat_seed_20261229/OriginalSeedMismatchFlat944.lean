import Mathlib.LinearAlgebra.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Original (10.13), same jointly related physical fine/coarse
vectors, not arbitrary independent rows. Rooted predictor gradient
correction annihilated by the same original noise target adjoint. -/
namespace XuGap
noncomputable section
variable {A B V W X:Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup X] [Module ℝ X]

theorem originalSeedMismatchFlat944 (Jd:A→ₗ[ℝ]V) (Q1 Qr:A→ₗ[ℝ]B)
    (ψ:A→ₗ[ℝ]X) (grad:X→ₗ[ℝ]B) (Mf:V→ₗ[ℝ]W) (Mn:B→ₗ[ℝ]W)
    (coarse:B→ₗ[ℝ]W) (κ:ℝ)
    (hRoot:∀ a,Qr a=Q1 a+grad (ψ a))
    (hGrad:∀ x,Mn (grad x)=0)
    (hCancel:∀ a,Mf (Jd a)=Real.sqrt κ • Mn (Q1 a))
    (hCoarse:∀ b,coarse b=Real.sqrt κ • Mn b)
    (a:A) (b:B) :
    Mf (Jd a)+Mn (Real.sqrt κ • (b-Qr a))-coarse b=0 := by
  rw [hRoot,hCancel,hCoarse,map_smul,map_sub,map_add,hGrad,add_zero]
  simp only [smul_sub]
  abel

#print axioms originalSeedMismatchFlat944
end
end XuGap
