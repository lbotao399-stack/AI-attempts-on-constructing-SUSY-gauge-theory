import ActualPortTargetPackedInitialSeedCore432
import ActualPortNativeFockThermal432
import ActualPortTargetHeatQuaternionicData432
/-! Literal actual negative-spinJ physical initial seed and original
native many-body quadratic dg produce the SAME CFC heat ket at u/2.
The scalar and cut are fixed; not an independently chosen heat state. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1300000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq
def actualPortTargetNativePackedSeedThermal432(U:Bkg (More N))(d:Site N)(u:ℝ) :=
  let V:=actualPortNativeGaugeField432 U
  let H:=actualPortTargetFineH432 d V
  let hH:IsSelfAdjoint H:=(actualPortTargetHeatQuaternionicData432 U d).1
  let hs:=actualPortTargetPackedInitialSeedCore432 N
  (congrArg (fun w:Wave (Tx N (Fin 3))=>acts (exp ((u/2) • dg H)) w) hs).trans
    (congrArg (fun A:FC (Tx N (Fin 3))=>acts A (pairWave (-(spin N (Fin 3) spinJ))))
      (actualPortNativeFockThermal432 H hH (u/2)))
end
end Paper
#print axioms Paper.actualPortTargetNativePackedSeedThermal432
