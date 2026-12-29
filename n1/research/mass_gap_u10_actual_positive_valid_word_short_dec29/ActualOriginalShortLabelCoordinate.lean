import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Complex.Basic
namespace XuGap
noncomputable section
variable {V A:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
/-- Original Short Eq4 / Symmetry Theorem3, on one homogeneous
fixed parity coordinate block. r is the original reference level;
normalize through E_q and the exact inverse L_{q,r}, not by changing
the physical profile. -/
def actualShortLabelCoord (a:ℂ) (Lqr:V≃ₗ[ℂ]V) (E:V→ₗ[ℂ]V) (v:V):V:=
  a⁻¹ • Lqr.symm (E v)
/-- Exact original column identity; a is a_r^4 and genuinely nonzero,
D_s is the same original column family and L_sr=L_sq L_qr. -/
theorem actualShortLabelCoord_read (a:ℂ) (ha:a≠0)
    (Lqr:V≃ₗ[ℂ]V) (Lsq Lsr:V→ₗ[ℂ]V) (D:V→ₗ[ℂ]A)
    (E:V→ₗ[ℂ]V) (hL:∀ v,Lsr v=Lsq (Lqr v)) (v:V):
    a • D (Lsr (actualShortLabelCoord a Lqr E v))=D (Lsq (E v)):=by
  rw [actualShortLabelCoord,map_smul,map_smul,smul_smul,mul_inv_cancel₀ ha,one_smul,hL,Lqr.apply_symm_apply]
#print axioms actualShortLabelCoord_read
end
end XuGap
