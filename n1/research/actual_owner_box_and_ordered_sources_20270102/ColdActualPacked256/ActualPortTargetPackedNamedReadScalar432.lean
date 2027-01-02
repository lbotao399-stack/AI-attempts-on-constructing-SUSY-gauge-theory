import ActualPortTargetPackedKernel432
import ActualPortPackedScalarKernelCong432
/-! Literal target scalar and affine CFC kernel naming using p244
exact equalities and a small generic congruence carrier. Proof-valued
definition avoids re-elaborating the massive physical equality. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 1800000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
def actualPortTargetPackedNamedReadScalar432(U:Bkg (More N))(d:Site N)(u:ℝ)
    (O:actualPortGrass432 (Tx N (Fin 3))) :=
  let h:=actualPortTargetPackedKernel432 U d u
  actualPortPackedScalarKernelCong432 _ _ _ _ _ _ _ h.1 h.2
    (actualPortTargetPackedWeightTime432 U d u) O
end
end Paper
#print axioms Paper.actualPortTargetPackedNamedReadScalar432
