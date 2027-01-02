import ActualPortTargetCenteredAdditiveRatio432
import ActualPortTargetGaugeMeasurableEquiv432
import ActualPortWilsonWeightLight432
import ActualPaperSmoothRadiusCutoffLight432
/-! Literal actual doubled target matrix Haar additive heat law
agrees with the same raw U ordinary integral through the true
measurable equivalence, same beta/cutoff/heat mass/time and mark.
The raw weight already IS the literal target Wilson scalar, retaining
all U-dependent labels; no extra Wilson factor. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.Lattice Matrix Finset MeasureTheory
noncomputable section
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
set_option maxHeartbeats 1100000
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]
def actualPortTargetAdditiveMatrixHeatIntegral432(β rCut:ℝ)(d:Site N)(u mu:ℝ)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432)):ℂ:=
  let C:=actualPortAuxPhysicalCharge432 N
  ∫V:TargetNativeGaugeField (N*2),
    ((actualPortTargetWilsonWeight432 β (actualPaperSmoothRadiusCutoff432 rCut) V:ℂ)*
      (actualPortTargetAuxHeatWeight432 d u V:ℂ))*
      actualPortBerezinLight432 (actualPortGrassGaussian432 (C*actualPortTargetAuxHeatOperator432 d u mu V)*
        (((w ((actualPortGaugeMeasurableEquiv432 (N*2)).symm V)).map
          fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod))
    ∂actualPortTargetGaugeMeasureLight432 (N*2)
theorem actualPortTargetAdditiveMatrixHeatIntegral432_eq(β rCut:ℝ)(d:Site N)(u mu:ℝ)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432)):
    actualPortTargetAdditiveMatrixHeatIntegral432 β rCut d u mu w=
      actualPortTargetAdditiveOrdinaryHeatIntegral432 β rCut d u mu w:=by
  unfold actualPortTargetAdditiveMatrixHeatIntegral432 actualPortTargetAdditiveOrdinaryHeatIntegral432
  try dsimp only
  rw [actualPortGaugeIntegralTransport432]
  apply integral_congr_ae
  filter_upwards [] with U
  try dsimp only
  have hu:(actualPortGaugeMeasurableEquiv432 (N*2)).symm (actualPortNativeGaugeField432 U)=U:=by
    rw [←actualPortGaugeMeasurableEquivApply432]
    exact MeasurableEquiv.symm_apply_apply _ U
  rw [hu] <;> rfl

theorem actualPortTargetAdditiveMatrixHeatRatio432(β rCut:ℝ)(d:Site N)(u mu:ℝ)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432)):
    actualPortTargetAdditiveMatrixHeatIntegral432 β rCut d u mu w/
      actualPortTargetAdditiveMatrixHeatIntegral432 β rCut d u mu (fun _=>[])=
    actualPortTargetAdditiveOrdinaryHeatIntegral432 β rCut d u mu w/
      actualPortTargetAdditiveOrdinaryHeatIntegral432 β rCut d u mu (fun _=>[]):=by
  rw [actualPortTargetAdditiveMatrixHeatIntegral432_eq,actualPortTargetAdditiveMatrixHeatIntegral432_eq]
end
end Paper
#print axioms Paper.actualPortTargetAdditiveMatrixHeatIntegral432_eq
#print axioms Paper.actualPortTargetAdditiveMatrixHeatRatio432
