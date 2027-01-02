import ActualPortPackedNegativeMassRead432
import ActualPortTargetPackedMassData432
import ActualPortTargetProperShapeHeat432
import ActualPortTargetHeatOrderedCut432
/-! Full actual doubled physical negative-J packed read to the SAME
actual centered PRE kernel and heat time. Exact actual physical
charge/cut and common phase; original mark has fixed negative X
coefficient basis. Inferred proof-valued reentry avoids giant header. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1800000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq
def actualPortTargetPackedNegativeMassNativeOrdered432(U:Bkg (More N))(d:Site N)(u:ℝ)(r:ℂ)
    (O:actualPortGrass432 (Tx N (Fin 3))) :=
  let V:=actualPortNativeGaugeField432 U
  let H:=actualPortTargetFineH432 d V
  let J:=spin N (Fin 3) spinJ
  let C:=spin N (Fin 3) actualPortTargetChargeLight432
  let cut:=actualPortTargetLowerCut432 N
  let hD:=actualPortTargetPackedMassData432 N
  let A:=cfc (fun x:ℝ=>Real.exp ((u/2)*x)) H
  actualPortPackedNegativeMassRead432 cut J C A hD.1
    (actualPortTargetPhysicalCutSupportOrdered432 N) hD.2.1
    (by first | exact hD.2.2.1 | rw [actualPortTargetCutDecEq432 N];exact hD.2.2.1)
    hD.2.2.2.1
    (by first | exact hD.2.2.2.2.1 | rw [actualPortTargetCutDecEq432 N];exact hD.2.2.2.2.1)
    hD.2.2.2.2.2 r O

end
end Paper
#print axioms Paper.actualPortTargetPackedNegativeMassNativeOrdered432
