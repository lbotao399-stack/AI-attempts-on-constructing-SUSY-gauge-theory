import ActualPortTargetHeatQuaternionicData432
import ActualPortHeatActualPairedCFC432
import ActualPortTargetHeatOrderedCut432
/-! Actual doubled physical U,H and same selected AP cut with a
single paired roster supplying every real CFC functional multiplier.
No independent gauge-dependent phase or physical overlap inversion. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
variable {N:Side}
def actualPortTargetHeatPairedCFC432(U:Bkg (More N))(d:Site N)[LinearOrder (Tx N (Fin 3))] :=
  let H:=actualPortTargetFineH432 d (actualPortNativeGaugeField432 U)
  let J:Op (Tx N (Fin 3)):=spin N (Fin 3) spinJ
  let h:=actualPortTargetHeatQuaternionicData432 U d
  actualPortHeatActualPairedCFC432 H J
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr h.1)
    h.2.1 h.2.2.1
    (by
      first
      | exact h.2.2.2.1
      | rw [actualPortTargetCutDecEq432 N]
        exact h.2.2.2.1)
    h.2.2.2.2

end
end Paper
#print axioms Paper.actualPortTargetHeatPairedCFC432
