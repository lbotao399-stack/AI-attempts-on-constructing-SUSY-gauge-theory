import ActualOriginalMaskedVariableWickJan02
import ActualOriginalCorrectedFieldAgreementJan02
import ActualOldHistoryPhysicalStationaryRead432
import B7ActualOldMeasuredStationaryChronology432
import B7ActualOrdinaryPriorStationaryMeasuredGraphReentry432

/-! Actual measured stationary source, not independently supplied
Gin/Gout. Current state's literal prior data are retained, with
their own old centered coordinates and AP. The actual variable
spin list is the reverse of the literal gauge chronology.
Source candidate pending native replay. -/
noncomputable section
namespace Step17Source.Occupied.OriginalMeasuredVariableGraphJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.Marked.CorrectedOrdinaryPrior
open Step17Source.Occupied.OriginalMaskedVariableWickJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
open XuGap.ActualOriginalMaskFrozenCommonFineJan02
open XuGap.ActualNativeCanonicalLiftPath851

variable {N M:ℕ+}{Read Key I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩

/-- Same measured tensor and exact labels/decoder, copied
definitionally, with no new numerical parameter. -/
def measuredToHistory (G:ActualOrdinaryStationaryData N):
    ActualOldHistoryPhysicalStationary432 N :=
  ⟨G.inc,G.key1,G.key2,G.decode1,G.decode2,G.G1,G.G2⟩

variable (T:ActualOldMeasuredStationaryState N M Read Key I)
local notation "C" => T.template.common

def priorActualMeasuredStationary
    (Fσ:Config N.val)(readF:Link N.val→List Read):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  (measuredToHistory C.Gin).incomingBank (actualSmoothStepFromGauge432 C.gaugeStep)
    (centeredFineOfOriginal N C.gaugeStep.L C.cutF Fσ)
    (actualCenteredFineCut N C.gaugeStep.L C.cutF)
    (fineReadOfOriginal N C.gaugeStep.L C.cutF readF) C.a

def outgoingActualMeasuredStationary
    (W:Config M.val)(readW:Link M.val→List Read):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  (measuredToHistory T.Gout).bank
    (centeredCoarseOfOriginal M C.cutC W) (actualCenteredCoarseCut M C.cutC)
    (coarseReadOfOriginal M C.cutC readW) C.gaugeStep.L C.a

def actualMeasuredVariableMaskedBank
    (U V:Config N.val)(W:Config M.val)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (raw repaired assignment colRead incomingRead:Link N.val→List Read)
    (coarse:Link M.val→List Read)(z:ℂ):
    OneSiteStepBank N M Read :=
  let Gin:=priorActualMeasuredStationary T
    (maskFrozenFine C.gaugeStep.L W U V assigned F d0 χ)
    (correctedFineRead N M C.gaugeStep.L assigned F raw repaired assignment coarse)
  let Gout:=outgoingActualMeasuredStationary T W coarse
  ordinaryMaskedVariableBank N M C.gaugeStep C.gaugeHs.reverse U V W assigned F d0 χ
    C.cutF C.cutC C.η C.K C.a raw repaired assignment colRead incomingRead coarse Gin Gout z

/-- The old actual fine-to-coarse spin history and the variable
coarse-to-fine source describe exactly the same filter, not
merely the same total width. -/
theorem actualMeasuredVariableFilter (q:HistMomentum):
    actualSmoothHistoryFilter C.spinHs q =
      actualSpinHistoryFilter C.gaugeHs.reverse q := by
  rw [T.template.spinHistory_eq]
  exact actualSmoothHistoryFromGauge_filter432 C.gaugeHs q

theorem actualMeasuredNextVariableHistory:
    (T.gaugeOut).reverse = C.gaugeStep :: C.gaugeHs.reverse := by
  simp [ActualOldMeasuredStationaryState.gaugeOut,List.reverse_append]

/-- Same input data as the ACTUAL preceding measured output. The
old constructor fixes the incoming data, gauge history and cut. -/
theorem adjacentMeasuredIncoming {P:ℕ+}{PrevRead PrevKey PrevI:Type}
    [Fintype PrevI][Nonempty PrevI][DecidableEq PrevI]
    (prev:ActualOldMeasuredStationaryState P N PrevRead PrevKey PrevI)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutC:Paper.Lattice M)(forest:ActualAuxiliaryForestPaths N.val)
    (priorC3:Key→ActualOrdinaryClassicalC3Record N)
    (incOut:ActualStationaryAxisIncidence M)(σout lo hi η K a:ℝ)
    (readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read):
    (actualOldNextMeasuredStationaryState prev step hNM row data cutC forest priorC3
      incOut σout lo hi η K a readX readC).template.common.Gin=prev.Gout := rfl

variable {agree:Read→Prop}

def priorActualMeasuredRead
    (Fσ Fσ':Config N.val)(readF:Link N.val→List Read)
    (hf:∀e,(∀b∈readF e,agree b)→Fσ e=Fσ' e):
    ActualCountablePathReadAgreement432
      (priorActualMeasuredStationary T Fσ readF)
      (priorActualMeasuredStationary T Fσ' readF) agree :=
  (measuredToHistory C.Gin).incomingRead (actualSmoothStepFromGauge432 C.gaugeStep)
    _ _ (actualCenteredFineCut N C.gaugeStep.L C.cutF)
    (fineReadOfOriginal N C.gaugeStep.L C.cutF readF) C.a
    (actualCenteredFineReadAgreement N C.gaugeStep.L C.cutF Fσ Fσ' readF hf)

def outgoingActualMeasuredRead
    (W W':Config M.val)(readW:Link M.val→List Read)
    (hw:∀e,(∀b∈readW e,agree b)→W e=W' e):
    ActualCountablePathReadAgreement432
      (outgoingActualMeasuredStationary T W readW)
      (outgoingActualMeasuredStationary T W' readW) agree :=
  (measuredToHistory T.Gout).bankRead _ _ (actualCenteredCoarseCut M C.cutC)
    (coarseReadOfOriginal M C.cutC readW) C.gaugeStep.L C.a
    (actualCenteredCoarseReadAgreement M C.cutC W W' readW hw)

/-- At identity links the complete prior/outgoing paths have
immutable shape; scaling the same actual graph to zero preserves
labels and gives zero numerical coefficient. These coefficient
identities do not evaluate any new stationary state. -/
theorem measuredPriorFlatZero
    (Fσ Fσ':Config N.val)(readF:Link N.val→List Read)
    (hf:∀e,(∀b∈readF e,agree b)→Fσ e=Fσ' e)
    (i j:SpinSite N)(p:(priorActualMeasuredStationary T Fσ readF).Path i j):
    ((priorActualMeasuredStationary T Fσ readF).scale 0).coeff i j p =
    ((priorActualMeasuredStationary T Fσ' readF).scale 0).coeff i j
      ((priorActualMeasuredRead T Fσ Fσ' readF hf).shape i j p) := by
  simp [ActualCountableColorPath.scale]

theorem measuredOutgoingFlatZero
    (W W':Config M.val)(readW:Link M.val→List Read)
    (hw:∀e,(∀b∈readW e,agree b)→W e=W' e)
    (i j:SpinSite M)(p:(outgoingActualMeasuredStationary T W readW).Path i j):
    ((outgoingActualMeasuredStationary T W readW).scale 0).coeff i j p =
    ((outgoingActualMeasuredStationary T W' readW).scale 0).coeff i j
      ((outgoingActualMeasuredRead T W W' readW hw).shape i j p) := by
  simp [ActualCountableColorPath.scale]

end Step17Source.Occupied.OriginalMeasuredVariableGraphJan02
end
#print axioms Step17Source.Occupied.OriginalMeasuredVariableGraphJan02.actualMeasuredVariableFilter
#print axioms Step17Source.Occupied.OriginalMeasuredVariableGraphJan02.actualMeasuredNextVariableHistory
#print axioms Step17Source.Occupied.OriginalMeasuredVariableGraphJan02.adjacentMeasuredIncoming
#print axioms Step17Source.Occupied.OriginalMeasuredVariableGraphJan02.priorActualMeasuredRead
#print axioms Step17Source.Occupied.OriginalMeasuredVariableGraphJan02.outgoingActualMeasuredRead
#print axioms Step17Source.Occupied.OriginalMeasuredVariableGraphJan02.measuredPriorFlatZero
#print axioms Step17Source.Occupied.OriginalMeasuredVariableGraphJan02.measuredOutgoingFlatZero
