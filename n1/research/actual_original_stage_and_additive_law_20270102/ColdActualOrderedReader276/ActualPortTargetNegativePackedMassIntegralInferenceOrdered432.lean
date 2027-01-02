import ActualPortTargetPackedNegativeMassNativeOrdered432
import ActualPortTargetNativePackedAffineHeatRatio432
/-! Direct inferred integral of the exact actual physical common-
phase identity, same literal raw Haar and Wilson scalar, arbitrary
U-dependent mark. No giant dependent readout header, no additional
line normalization. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
def actualPortTargetNegativePackedMassIntegralInferenceOrdered432(β rCut:ℝ)(d:Site N)(u:ℝ)(r:ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))) :=
  integral_congr_ae (μ:=YM.Wilson.prior SU.group (More N))
    (Filter.Eventually.of_forall (fun U:Bkg (More N)=>
      congrArg (fun z:ℂ=>actualPortNativePackedAffineGaugeWeight432 β rCut U*z)
        (actualPortTargetPackedNegativeMassNativeOrdered432 U d u r (O U))))
end
end Paper
#print axioms Paper.actualPortTargetNegativePackedMassIntegralInferenceOrdered432
