import ActualPortTargetNegativeNativeSeedMassRead432
import ActualPortTargetNativePackedAffineHeatRatio432
/-! Actual finite native negative packed seedR, native dg kinetic and
analytic centered mass marked normalized physical raw Haar law.
Both identical empty and arbitrary U-dependent mark use the same
actual old native ket and Wilson scalar, no per-fibre denominator. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
def actualPortTargetNegativeNativeSeedMassIntegralEq432(β rCut:ℝ)(d:Site N)(u:ℝ)(r:ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))) :=
  integral_congr_ae (μ:=YM.Wilson.prior SU.group (More N))
    (Filter.Eventually.of_forall (fun U:Bkg (More N)=>
      congrArg (fun z:ℂ=>actualPortNativePackedAffineGaugeWeight432 β rCut U*z)
        (actualPortTargetNegativeNativeSeedMassRead432 U d u r (O U))))
def actualPortTargetNegativeNativeSeedMassRatio432(β rCut:ℝ)(d:Site N)(u:ℝ)(r:ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))) :=
  congrArg₂ (fun a b:ℂ=>a/b)
    (actualPortTargetNegativeNativeSeedMassIntegralEq432 β rCut d u r O)
    (actualPortTargetNegativeNativeSeedMassIntegralEq432 β rCut d u r (fun _=>1))
end
end Paper
#print axioms Paper.actualPortTargetNegativeNativeSeedMassIntegralEq432
#print axioms Paper.actualPortTargetNegativeNativeSeedMassRatio432
