import B7ActualOldOrdinaryStationaryMeasuredFromPhysical432
import B7ActualOldOrdinarySameXMeasuredTemplateHeld432

/-! Literal OLD original microscopic stationary initialization.
No prior ordinary steps and G_N=I_N=0. The actual initialized
classical C3_N is retained (primary §9.5.2 p90); it is not empty. This is not a hard-two retained
start; the old gauge fine pole is Wilson and spin width one.
The current step and true selected predictor/forest/row data
remain the actual original physical source. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked.VariableHistory
open XuGap.ActualFiniteSU2OverlapU01

variable {N M:ℕ+}{Read Key I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Genuine empty prior graph occurrence roster for the actual
old bare stationary state, not an arbitrary dense zero-matrix
replacement for a prior nonempty physical state. -/
def actualOldBareStationaryGraphData (inc:ActualStationaryAxisIncidence N):
    ActualOrdinaryStationaryData N where
  inc:=inc
  key1:=fun _ _=>Empty
  key2:=fun _ _=>Empty
  decode1:=fun _ _ p=>Empty.elim p
  decode2:=fun _ _ p=>Empty.elim p
  G1:=fun _ _ _ _ _ _ _=>0
  G2:=fun _ _ _ _ _ _ _=>0

/-- Actual original old first ordinary step: gauge and spin lists
literally empty; actual current spin step from same gauge step.
The incoming C3 roster is the actual initialized Wilson matching
array, not a second raw Wilson cubic. This is the original
bare Wilson physical Taylor state; actual current physical row
and true selected predictor data must be supplied from original
admitted chart, not newly fitted. -/
def actualOldBareFirstStationaryTemplate
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (forest:ActualAuxiliaryForestPaths N.val)
    (incIn:ActualStationaryAxisIncidence N)
    (priorC3:Key→ActualOrdinaryClassicalC3Record N)
    (η K a:ℝ)
    (readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read):
    ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I where
  common:=
    { gaugeHs:=[]
      gaugeStep:=step
      spinHs:=[]
      spinStep:=actualSmoothStepFromGauge432 step
      width_eq:=rfl
      hNM:=hNM
      row:=row
      data:=data
      cutF:=cutF
      cutC:=cutC
      forest:=forest
      priorC3:=priorC3
      Gin:=actualOldBareStationaryGraphData incIn
      η:=η
      K:=K
      a:=a
      readX:=readX
      readC:=readC }
  spinHistory_eq:=rfl
  spinStep_eq:=rfl

/-- Original empty I_N incoming scalar tensor. Its true full measured
moment is zero by linearity; the actual old measured first graph/log
uses this input and no prior scalar occurrences. No hidden current
Rout or unit compensation is deleted. -/
def actualOldBareStationaryScalarTensor:
    ActualStationaryScalarTensor N:=
  fun _ _ _=>0

/-- Full actual previous scalar moment at the old microscopic
bare state is identically zero, not a finite-keep estimate. -/
theorem actualOldBareStationaryUf_zero (inc:ActualStationaryAxisIncidence N):
    actualStationaryMeasuredUf inc (actualOldBareStationaryScalarTensor (N:=N))=0:=by
  simp [actualStationaryMeasuredUf,actualStationaryMeasuredMomentTrace,
    actualStationaryScalarPairMoment,actualStationaryScalarMomentEntry,
    actualOldBareStationaryScalarTensor]

/-- At the exact microscopic bare initial state, the complete prior
scalar root is zero on every field. This is true before any
physical contour or finite keep. Later measured scalar never uses
this empty prior except the actual startup case. -/
theorem actualOldBarePriorScalarRoot_zero
    (σ:ℝ)(inc:ActualStationaryAxisIncidence N)
    (U:Paper.GaugeField N)(x:Paper.Lattice N):
    actualOldStationaryAveragedScalarRootValue [] σ inc
      (actualOldBareStationaryScalarTensor (N:=N)) 0 U x=0:=by
  simp [actualOldStationaryAveragedScalarRootValue,actualStationaryScalarPairValue,
    actualStationaryScalarColorReality,actualOldBareStationaryScalarTensor]

end Step17Source.Occupied.Marked
