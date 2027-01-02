import ActualPortTargetNativePackedAffineHeatRatio432
import ActualPortTargetPackedNamedReadScalarOrdered432
/-! Inferred exact integral of the named target PRE C D0/time-weight
identity on same actual raw Haar and Wilson weight. Parenthesized
complex product retained to avoid dependent type re-elaboration. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
def actualPortTargetPackedNamedIntegralInference432(β r:ℝ)(d:Site N)(u:ℝ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))) :=
  integral_congr_ae (μ:=YM.Wilson.prior SU.group (More N))
    (Filter.Eventually.of_forall (fun U:Bkg (More N)=>
      congrArg (fun z:ℂ=>actualPortNativePackedAffineGaugeWeight432 β r U*z)
        (actualPortTargetPackedNamedReadScalarOrdered432 U d u (O U))))
end
end Paper
#print axioms Paper.actualPortTargetPackedNamedIntegralInference432
