import ActualPortTargetPackedKernelOrdered432
import ActualPortPackedScalarKernelCong432
/-! Exact same named scalar reentry, now literal ordered complement
of the actual native packed reader rather than default DecidableEq. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
def actualPortTargetPackedNamedReadScalarOrdered432(U:Bkg (More N))(d:Site N)(u:ℝ)
    (O:actualPortGrass432 (Tx N (Fin 3))) :=
  let h:=actualPortTargetPackedKernelOrdered432 U d u
  actualPortPackedScalarKernelCong432 _ _ _ _ _ _ _ h.1 h.2
    (actualPortTargetPackedWeightTime432 U d u) O
end
end Paper
#print axioms Paper.actualPortTargetPackedNamedReadScalarOrdered432
