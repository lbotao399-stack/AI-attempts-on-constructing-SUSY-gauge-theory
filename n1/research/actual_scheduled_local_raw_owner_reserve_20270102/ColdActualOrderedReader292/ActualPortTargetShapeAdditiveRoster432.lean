import ActualPortTargetProperShapeNormalized432
import ActualPortTargetShapeLocalContact432
import ActualPortTargetAdditiveMatrixHeatRatio432
/-! Actual finite additive physical normalized target covariance for
literal U-dependent separated local coefficient rosters. Same proper
shape on raw U, site Tofu, selected AP spin/charge; actual whole
ordinary exterior polynomial and exact matrix Haar heat law.
No target IsMirror or fitted comparison presumed. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.SU YM.CF.Fock YM.Lattice Matrix Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1300000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {N:Side}[LinearOrder (AuxTx432 N)][LinearOrder (AuxTx432 N⊕AuxTx432 N)]
def actualPortShapeRawRoster432(a:Shape)(S:UNI SpinIdx)(d:Site N)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432))(U:Bkg (More N)):=
  actualPortShapeLocalRoster432 a S d (w (stir inert a U))
def actualPortShapeMatrixOrdinaryPolynomial432
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432))
    (V:TargetNativeGaugeField (N*2)):actualPortGrass432 (AuxTx432 N):=
    (((w ((actualPortGaugeMeasurableEquiv432 (N*2)).symm V)).map
      fun e=>actualPortGeneralConstOrdinary432 e.1 e.2).prod)

theorem actualPortShapeRawRosterSeparated432(a:Shape)(S:UNI SpinIdx)(d:Site N)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432))
    (hw:∀U,((w U).map Prod.fst).Nodup):∀U,
      ((actualPortShapeRawRoster432 a S d w U).map Prod.fst).Nodup:=by
  intro U
  exact actualPortShapeLocalRosterSeparated432 a S d (w (stir inert a U)) (hw _)

theorem actualPortShapeMatrixRosterMarked432(a:Shape)(S:UNI SpinIdx)(d:Site N)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432)):
    actualPortShapeMatrixOrdinaryPolynomial432 (actualPortShapeRawRoster432 a S d w)=
      actualPortTargetShapeMarked432 a S d (actualPortShapeMatrixOrdinaryPolynomial432 w):=by
  funext V
  obtain ⟨U,rfl⟩:∃U:Bkg (More N),actualPortNativeGaugeField432 U=V:=
    ⟨(actualPortGaugeMeasurableEquiv432 (N*2)).symm V,(actualPortGaugeMeasurableEquiv432 (N*2)).apply_symm_apply V⟩
  unfold actualPortShapeMatrixOrdinaryPolynomial432 actualPortTargetShapeMarked432 actualPortShapeRawRoster432
  rw [actualPortTargetShapeGaugeNative432]
  have hu:∀U:Bkg (More N),(actualPortGaugeMeasurableEquiv432 (N*2)).symm (actualPortNativeGaugeField432 U)=U:=by
    intro U
    rw [←actualPortGaugeMeasurableEquivApply432]
    exact MeasurableEquiv.symm_apply_apply _ U
  dsimp only
  rw [hu,hu]
  exact (actualPortShapeLocalRosterOrdinary432 a S d (w (stir inert a U))).symm

theorem actualPortTargetAdditiveMatrixWholeRebind432(β r:ℝ)(d:Site N)(u mu:ℝ)
    (w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432)):
    actualPortTargetAdditiveMatrixHeatIntegral432 β r d u mu w=
      actualPortTargetAuxWholeIntegral432 β r u mu d (actualPortShapeMatrixOrdinaryPolynomial432 w):=by
  unfold actualPortTargetAdditiveMatrixHeatIntegral432 actualPortTargetAuxWholeIntegral432
    actualPortShapeMatrixOrdinaryPolynomial432 actualPortAuxPhysicalCharge432
  apply integral_congr_ae
  filter_upwards [] with V
  rw [Complex.real_smul,Complex.ofReal_mul]

theorem actualPortShapeAdditiveRosterRatio432(a:Shape)(S:UNI SpinIdx)(h:JetS a.s false false S)
    (β r:ℝ)(d:Site N)(u mu:ℝ)(w:Bkg (More N)→List (Site N×ActualPortLocalConstCoeff432)):
    actualPortTargetAdditiveMatrixHeatIntegral432 β r d u mu (actualPortShapeRawRoster432 a S d w)/
      actualPortTargetAdditiveMatrixHeatIntegral432 β r d u mu (fun _=>[])=
    actualPortTargetAdditiveMatrixHeatIntegral432 β r d u mu w/
      actualPortTargetAdditiveMatrixHeatIntegral432 β r d u mu (fun _=>[]):=by
  rw [actualPortTargetAdditiveMatrixWholeRebind432,actualPortTargetAdditiveMatrixWholeRebind432 β r d u mu w,
    actualPortShapeMatrixRosterMarked432 a S d w,actualPortTargetShapeAuxWhole432 a S h β r u mu d]
end
end Paper
#print axioms Paper.actualPortShapeRawRosterSeparated432
#print axioms Paper.actualPortShapeMatrixRosterMarked432
#print axioms Paper.actualPortTargetAdditiveMatrixWholeRebind432
#print axioms Paper.actualPortShapeAdditiveRosterRatio432
