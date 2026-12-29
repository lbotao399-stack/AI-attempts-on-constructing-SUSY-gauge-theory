import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Prod

/-! Literal no-hole affine rows (10.15)/(10.28).
The same absolute stationary field Atr B and copying map Tcp
are used for both curvature and rooted predictor. Equation (8.34)
matches the selected doubled fine/noise target in BOTH components. -/
namespace XuGap
noncomputable section
variable {B A V:Type*} [AddCommGroup B] [Module ℝ B] [AddCommGroup A] [Module ℝ A]
  [AddCommGroup V] [Module ℝ V]

def originalRemoteFlatRows944 (Jd:A→ₗ[ℝ]V) (Qr:A→ₗ[ℝ]B)
    (Tcp:B→ₗ[ℝ]A) (κ:ℝ) (targetF:B→ₗ[ℝ]V) (targetN:B→ₗ[ℝ]B)
    (b:B) (a:A):V×B :=
  (Jd (Tcp b+a)-targetF b,Real.sqrt κ • (b-Qr (Tcp b+a))-targetN b)

theorem originalRemoteFlatResidualZero944 (Jd:A→ₗ[ℝ]V) (Qr:A→ₗ[ℝ]B)
    (Tcp Atr A0:B→ₗ[ℝ]A) (K0:Module.End ℝ B) (κ:ℝ) (hk:0<κ)
    (targetF:B→ₗ[ℝ]V) (targetN:B→ₗ[ℝ]B)
    (hCurv:∀ b,Jd (Atr b)=Jd (A0 b))
    (hRoot:∀ b,Qr (Atr b)=b-κ⁻¹ • K0 b)
    (hTargetF:∀ b,targetF b=Jd (A0 b))
    (hTargetN:∀ b,targetN b=(Real.sqrt κ)⁻¹ • K0 b) (b:B):
    originalRemoteFlatRows944 Jd Qr Tcp κ targetF targetN b (Atr b-Tcp b)=0 := by
  have hsum:Tcp b+(Atr b-Tcp b)=Atr b:=by abel
  have hs:Real.sqrt κ*κ⁻¹=(Real.sqrt κ)⁻¹:=by
    have hp:0<Real.sqrt κ:=Real.sqrt_pos.2 hk
    rw [←Real.sq_sqrt hk.le]
    field_simp [hp.ne']
  simp only [originalRemoteFlatRows944,hsum,hCurv,hTargetF,hTargetN,hRoot,sub_self,
    sub_sub_cancel,smul_smul,hs,Prod.zero_eq_mk]

#print axioms originalRemoteFlatResidualZero944
end
end XuGap
