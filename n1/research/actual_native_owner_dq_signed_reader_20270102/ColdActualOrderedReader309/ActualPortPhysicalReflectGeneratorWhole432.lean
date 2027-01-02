import ActualPortPhysicalReflectGeneratorExact432
import ActualPortTargetMirrorInvolution432
/-! Exact original reflected physical generator after literal inverse
sigma basis. This is BEFORE the true selected AP seam relocation and
the whole old Reflect.chord parity factor. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 900000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
theorem actualPortPhysicalReflectGeneratorWhole432
    (X:Sheen m B)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3)
    {θ:actualPortGrass432 (Tx (CSide m B) (Fin 3))→actualPortGrass432 (Tx (CSide m B) (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    actualPortOriginalToPhysicalSigma432 (CSide m B) (actualPortPhysicalReflectedSigmaGen432 X 3 x b a)=
      Complex.I • θ (actualPortGrassGen432 (x,b,a)):=by
  rw [actualPortPhysicalReflectedSigmaGenLocalPhysical432,h.gluino]
  rw [Fintype.sum_prod_type,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_eq_single a]
  · rw [actualPortPhysicalReflectGenPartner432,actualPortTargetMirrorMatter432]
    simp only [Matrix.one_apply,if_true,mul_one,smul_smul]
  · intro c hc hca
    rw [actualPortPhysicalReflectGenPartner432]
    simp [Matrix.one_apply,Ne.symm hca]
  · simp
end
end Paper
#print axioms Paper.actualPortPhysicalReflectGeneratorWhole432
