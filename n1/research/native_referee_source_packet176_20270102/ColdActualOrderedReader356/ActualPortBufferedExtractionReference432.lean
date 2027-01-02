import ActualPortBufferedFinePhysicalExtract432
import ActualPortOriginalChargeIndependent432
/-! The canonical recovered sigma observable is independent of
which actual Sheen supplies postC. In the literal SU(2) adjoint
port the charge is already strict constant; no arbitrary selector,
gauge-dependent phase or extra reference choice enters W. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Brace YM.CF.Dial YM.CF.Tulip YM.CF.Fock YM.Lattice
noncomputable section
variable {m B:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
theorem actualPortBufferedOriginalFineSigmaReference432(X Y:Sheen m B)(A:FC (Single (CSide m B))):
    actualPortBufferedOriginalFineSigma432 X A=actualPortBufferedOriginalFineSigma432 Y A:=by
  unfold actualPortBufferedOriginalFineSigma432
  rw [actualPortOriginalPostCIndependent432 X Y]
theorem actualPortBufferedPhysicalFineSigmaReference432(X Y:Sheen m B)(d:Site (CSide m B))(A:FC (Single (CSide m B))):
    actualPortBufferedPhysicalFineSigma432 X d A=actualPortBufferedPhysicalFineSigma432 Y d A:=by
  unfold actualPortBufferedPhysicalFineSigma432
  rw [actualPortBufferedOriginalFineSigmaReference432 X Y]
end
end Paper
#print axioms Paper.actualPortBufferedOriginalFineSigmaReference432
#print axioms Paper.actualPortBufferedPhysicalFineSigmaReference432
