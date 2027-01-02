import ActualPortTargetPackedNamedRatioDirect432
import ActualPortCenteredPreMassMapped432
/-! Direct exact normalized actual centered mass law in the SAME
native physical packed integral. Both marked and EMPTY carrier
include the literal same mass Gaussian and source scale. No division
by a configuration-space amplitude, no fitted discrepancy assumed. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1100000
variable {N:Side}[LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq
def actualPortCenteredPackedSource432(m b:ℂ)(O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3)))
    (U:Bkg (More N)):actualPortGrass432 (Tx N (Fin 3)):=
  actualPortGrassGaussian432 (m • spin N (Fin 3) actualPortTargetChargeLight432)*
    ExteriorAlgebra.map (b • (1:Op (Tx N (Fin 3)))).toLin' (O U)
def actualPortNativeCenteredPREHeatIntegral432(β r:ℝ)(d:Site N)(u:ℝ)(m:ℂ)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):ℂ:=
  let C:=spin N (Fin 3) actualPortTargetChargeLight432
  ∫U:Bkg (More N),
    let V:=actualPortNativeGaugeField432 U
    actualPortNativePackedAffineGaugeWeight432 β r U*(actualPortTargetAuxHeatWeight432 d u V:ℂ)*
      actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxPreKernel432 C ((1-m) • (C*actualPortTargetAuxHeatOperator432 d u 0 V)+m • C))*
          actualPortAuxFirstAlg432 (O U))
    ∂YM.Wilson.prior SU.group (More N)
theorem actualPortNativeCenteredPREHeatIntegral432_eq(β r:ℝ)(d:Site N)(u:ℝ)(m a b:ℂ)
    (ha:a*a*(1-m)=1)(hb:b*b=1-m)(hab:a*b=1)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortNativeAffinePREHeatIntegral432 β r d (u/2) (actualPortCenteredPackedSource432 m b O)=
      actualPortNativeCenteredPREHeatIntegral432 β r d u m O:=by
  rw [actualPortNativeNamedPREHeatIntegral432_eq]
  unfold actualPortNativeNamedPREHeatIntegral432 actualPortNativeCenteredPREHeatIntegral432
  dsimp only
  apply integral_congr_ae
  filter_upwards [] with U
  unfold actualPortCenteredPackedSource432
  rw [actualPortCenteredPreMassMapped432 _ _ m a b ha hb hab]

theorem actualPortTargetPackedCenteredRatioDirect432(β r:ℝ)(d:Site N)(u:ℝ)(m a b:ℂ)
    (ha:a*a*(1-m)=1)(hb:b*b=1-m)(hab:a*b=1)
    (O:Bkg (More N)→actualPortGrass432 (Tx N (Fin 3))):
    actualPortNativePackedAffineHeatIntegral432 β r d (u/2) (actualPortCenteredPackedSource432 m b O)/
      actualPortNativePackedAffineHeatIntegral432 β r d (u/2) (actualPortCenteredPackedSource432 m b (fun _=>1))=
    actualPortNativeCenteredPREHeatIntegral432 β r d u m O/
      actualPortNativeCenteredPREHeatIntegral432 β r d u m (fun _=>1):=by
  rw [actualPortNativePackedAffineHeatIntegral432_eq,actualPortNativePackedAffineHeatIntegral432_eq,
    actualPortNativeCenteredPREHeatIntegral432_eq β r d u m a b ha hb hab,
    actualPortNativeCenteredPREHeatIntegral432_eq β r d u m a b ha hb hab,
    mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num:(2:ℂ)≠0))]
end
end Paper
#print axioms Paper.actualPortNativeCenteredPREHeatIntegral432_eq
#print axioms Paper.actualPortTargetPackedCenteredRatioDirect432
