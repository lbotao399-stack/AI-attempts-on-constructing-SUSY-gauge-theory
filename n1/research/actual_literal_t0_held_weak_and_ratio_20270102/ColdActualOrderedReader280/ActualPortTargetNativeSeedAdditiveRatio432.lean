import ActualPortTargetNegativeNativeSeedMassRead432
import ActualPortTargetNegativePackedAdditiveRatio432
/-! Actual original native packed negative seedR/filled state,
quadratic kinetic dg at u/2 and analytic mass-before-mark, same
raw Wilson/Haar integral and identical empty carrier. Exact finite
normalized law to literal additive ordinary matrix CFC target. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq
def actualPortTargetNegativeNativeSeedIntegralEq432(β rCut:ℝ)(d:Site N)(u:ℝ)(r:ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))) :=
  integral_congr_ae (μ:=YM.Wilson.prior SU.group (More N))
    (Filter.Eventually.of_forall (fun U:Bkg (More N)=>
      congrArg (fun z:ℂ=>actualPortNativePackedAffineGaugeWeight432 β rCut U*z)
        (actualPortTargetNegativeNativeSeedToPackedRead432 U d u r (O U))))
def actualPortTargetNativeSeedAdditiveRatio432(β rCut:ℝ)(d:Site N)(u mu:ℝ)(hmu: -1<mu)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432))(hw:∀U,((w U).map Prod.fst).Nodup) :=
  let r:ℂ:=(mu/(1+mu):ℝ)
  let a:ℂ:=(Real.sqrt (1+mu):ℝ)
  let b:ℂ:=a⁻¹
  let O:=fun U=>ExteriorAlgebra.map (b • (1:Op (Tx N (Fin 3)))).toLin'
        (actualPortPackedAdditivePreSource432 b w U)
  (congrArg₂ (fun a b:ℂ=>a/b)
    (actualPortTargetNegativeNativeSeedIntegralEq432 β rCut d u r O)
    (actualPortTargetNegativeNativeSeedIntegralEq432 β rCut d u r (fun _=>1))).trans
    (actualPortTargetNegativePackedAdditiveRatio432 β rCut d u mu hmu w hw)
end
end Paper
#print axioms Paper.actualPortTargetNegativeNativeSeedIntegralEq432
#print axioms Paper.actualPortTargetNativeSeedAdditiveRatio432
