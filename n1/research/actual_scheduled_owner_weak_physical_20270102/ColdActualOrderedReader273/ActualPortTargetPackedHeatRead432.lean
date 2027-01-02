import ActualPortTargetPackedCFCNative432
import ActualPortTargetPackedNamedReadScalarAll432
import ActualPortPackedNamedHeatCombine432
/-! Actual doubled raw physical heat ket -> literal named target PRE
Gaussian at same U/cut and actual exterior mark. The generic scalar
combine deliberately avoids giant dependent equality elaboration. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
def actualPortTargetPackedHeatRead432(U:Bkg (More N))(d:Site N)(u:ℝ)
    (O:actualPortGrass432 (Tx N (Fin 3))) :=
  let h:=actualPortTargetPackedCFCNative432 U d (u/2) O
  let h2:=actualPortTargetPackedNamedReadScalarAll432 U d u O
  actualPortPackedNamedHeatCombine432 h h2
end
end Paper
#print axioms Paper.actualPortTargetPackedHeatRead432
