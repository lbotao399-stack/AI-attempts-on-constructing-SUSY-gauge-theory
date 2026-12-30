import OriginalActualNativeFreeMatrix948
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualNativeFreeMatrix948
open ActualFiniteSU2OverlapU01 OriginalActualFreeDFT948
noncomputable section
variable (n:ℕ) [NeZero n]

theorem meshDFT_apply (f:MeshFields n) (p q r s:Mesh n) :
    meshDFT n f p q r s =
      ∑ x:Mesh n, ∑ y:Mesh n, ∑ z:Mesh n, ∑ w:Mesh n,
        ZMod.stdAddChar (-(x*p)) • (ZMod.stdAddChar (-(y*q)) •
          (ZMod.stdAddChar (-(z*r)) • (ZMod.stdAddChar (-(w*s)) • f x y z w))) := by
  simp [meshDFT,dft2,LinearEquiv.trans_apply,ZMod.dft_apply,Finset.smul_sum]

/-- Inverse with each true counting normalization. The order below
is the reverse of the successive axis transforms. -/
theorem meshDFT_inv_apply (f:MeshFields n) (x y z w:Mesh n) :
    (meshDFT n).symm f x y z w =
      ∑ s:Mesh n, ∑ r:Mesh n, ∑ q:Mesh n, ∑ p:Mesh n,
        ((n:ℂ)⁻¹ • ZMod.stdAddChar (s*w)) •
          (((n:ℂ)⁻¹ • ZMod.stdAddChar (r*z)) •
          (((n:ℂ)⁻¹ • ZMod.stdAddChar (q*y)) •
          (((n:ℂ)⁻¹ • ZMod.stdAddChar (p*x)) • f p q r s))) := by
  simp [meshDFT,dft2,LinearEquiv.trans_apply,ZMod.invDFT_apply,
    Finset.smul_sum,smul_smul,mul_assoc]

end
end XuGap.OriginalActualNativeFreeMatrix948
#print axioms XuGap.OriginalActualNativeFreeMatrix948.meshDFT_apply
#print axioms XuGap.OriginalActualNativeFreeMatrix948.meshDFT_inv_apply
