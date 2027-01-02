import ActualPortTargetNativePackedAffineHeatRatio432
import ActualPortTargetPackedNamedReadScalarAll432
/-! Direct same-law normalized literal named CFC PRE heat kernel.
Use the already proved actual packed affine integral p247 and named
pointwise scalar p256, avoiding re-elaborating the dependent marked
reader in a giant equality. No independent source or fit. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1000000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq
def actualPortNativeNamedPREHeatIntegral432(β r:ℝ)(d:Site N)(u:ℝ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):ℂ:=
  let C:=spin N (Fin 3) actualPortTargetChargeLight432
  ∫U:Bkg (More N),
    let V:=actualPortNativeGaugeField432 U
    actualPortNativePackedAffineGaugeWeight432 β r U*(actualPortTargetAuxHeatWeight432 d u V:ℂ)*
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 C (C*actualPortTargetAuxHeatOperator432 d u 0 V))*actualPortAuxFirstAlg432 (O U))
    ∂YM.Wilson.prior SU.group (More N)
theorem actualPortNativeNamedPREHeatIntegral432_eq(β r:ℝ)(d:Site N)(u:ℝ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortNativeAffinePREHeatIntegral432 β r d (u/2) O=
      actualPortNativeNamedPREHeatIntegral432 β r d u O:=by
  unfold actualPortNativeAffinePREHeatIntegral432 actualPortNativeNamedPREHeatIntegral432
  dsimp only
  apply integral_congr_ae
  filter_upwards [] with U
  have h:=actualPortTargetPackedNamedReadScalarAll432 U d u (O U)
  simpa only [mul_assoc] using
    congrArg (fun x:ℂ=>actualPortNativePackedAffineGaugeWeight432 β r U*x) h

theorem actualPortTargetPackedNamedRatioDirect432(β r:ℝ)(d:Site N)(u:ℝ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortNativePackedAffineHeatIntegral432 β r d (u/2) O/
      actualPortNativePackedAffineHeatIntegral432 β r d (u/2) (fun _=>1)=
    actualPortNativeNamedPREHeatIntegral432 β r d u O/
      actualPortNativeNamedPREHeatIntegral432 β r d u (fun _=>1):=by
  rw [←actualPortNativeNamedPREHeatIntegral432_eq,←actualPortNativeNamedPREHeatIntegral432_eq]
  exact actualPortTargetNativePackedAffineHeatRatio432 β r d (u/2) O
end
end Paper
#print axioms Paper.actualPortNativeNamedPREHeatIntegral432_eq
#print axioms Paper.actualPortTargetPackedNamedRatioDirect432
