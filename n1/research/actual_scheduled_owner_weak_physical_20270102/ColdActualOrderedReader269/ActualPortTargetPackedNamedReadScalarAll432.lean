import ActualPortTargetPackedKernelOrderedAll432
import ActualPortPackedScalarKernelCong432
/-! Same exact physical scalar naming with all ordered generic matrix
operations, not only complement. No actual changed cut or law. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
def actualPortTargetPackedNamedReadScalarAll432(U:Bkg (More N))(d:Site N)(u:ℝ)
    (O:actualPortGrass432 (Tx N (Fin 3))) :=
  let h:=actualPortTargetPackedKernelOrderedAll432 U d u
  actualPortPackedScalarKernelCong432 _ _ _ _ _ _ _ h.1 h.2
    (actualPortTargetPackedWeightTimeOrderedAll432 U d u) O
end
end Paper
#print axioms Paper.actualPortTargetPackedNamedReadScalarAll432
