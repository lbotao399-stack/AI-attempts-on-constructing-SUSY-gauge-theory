import OriginalActualFreeDFT948
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualFreeDFT948
noncomputable section
variable (n:ℕ) [NeZero n]

/-- Explicit four-axis coefficient formula for the exact DFT, prior
to the AP half-character. -/
theorem dft4_apply (f:Fields n) (p q r s:Mesh n) :
    dft4 n f p q r s =
      ∑ x:Mesh n, ∑ y:Mesh n, ∑ z:Mesh n, ∑ w:Mesh n,
        ZMod.stdAddChar (-(x*p)) • (ZMod.stdAddChar (-(y*q)) •
          (ZMod.stdAddChar (-(z*r)) • (ZMod.stdAddChar (-(w*s)) • f x y z w))) := by
  simp [dft4,dft2,LinearEquiv.trans_apply,ZMod.dft_apply,Finset.smul_sum]

theorem apDFT_apply (b:Fin 4→Bool) (f:Fields n) (p q r s:Mesh n) :
    apDFT n b f p q r s =
      ∑ x:Mesh n, ∑ y:Mesh n, ∑ z:Mesh n, ∑ w:Mesh n,
        ZMod.stdAddChar (-(x*p)) • (ZMod.stdAddChar (-(y*q)) •
          (ZMod.stdAddChar (-(z*r)) • (ZMod.stdAddChar (-(w*s)) •
            (shiftPhase n b x y z w • f x y z w)))) := by
  rw [apDFT,LinearEquiv.trans_apply,dft4_apply]
  rfl

end
end XuGap.OriginalActualFreeDFT948
#print axioms XuGap.OriginalActualFreeDFT948.dft4_apply
#print axioms XuGap.OriginalActualFreeDFT948.apDFT_apply
