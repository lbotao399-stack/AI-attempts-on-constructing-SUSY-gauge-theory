import B7ActualOldBareFirstStationaryTemplate432

/-! Actual OLD original stationary coefficient chronology.
The base has literal empty old Wilson matter G/I and gauge/spin history;
its initialized Wilson matching C3 is retained. Every later numerical
prior Gin/Rin/uf is the previous genuine measured output, and
the gauge and spin histories and cut propagate exactly.
Actual new gauge C3 (the original emitted/retained coefficient),
actual row/predictor/forest geometry and true analytic source
bounds remain supplied by the original gauge chronology, not
invented by this numerical recursion. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked.VariableHistory
open XuGap.ActualFiniteSU2OverlapU01

structure ActualOldMeasuredStationaryState
    (N M:ℕ+)(Read Key I:Type)[Fintype I][Nonempty I][DecidableEq I] where
  template:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I
  incIn:ActualStationaryAxisIncidence N
  Rin:ActualStationaryScalarTensor N
  σin:ℝ
  incOut:ActualStationaryAxisIncidence M
  σout:ℝ
  lo hi:ℝ

namespace ActualOldMeasuredStationaryState
variable {N M:ℕ+}{Read Key I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (S:ActualOldMeasuredStationaryState N M Read Key I)

def Gout:ActualOrdinaryStationaryData M :=
  S.template.measuredGraphData S.incOut

def Rout:ActualStationaryScalarTensor M :=
  S.template.measuredRout2 S.σin S.incIn S.Rin S.lo S.hi

def uf:ℝ :=
  actualStationaryMeasuredUf S.incOut S.Rout

def gaugeOut:List ActualOrdinaryHistoryStep :=
  S.template.common.gaugeHs++[S.template.common.gaugeStep]

def spinOut:List ActualSmoothOccupiedStep :=
  actualSmoothHistoryFromGauge432 S.gaugeOut

/-- Actual chronological spin output is the same prior mapped
history followed by the very same current smooth step. -/
theorem spinOut_eq:
    S.spinOut=S.template.common.spinHs++[S.template.common.spinStep]:=by
  unfold spinOut gaugeOut actualSmoothHistoryFromGauge432
  rw [List.map_append,←S.template.spinHistory_eq]
  simp [S.template.spinStep_eq]

end ActualOldMeasuredStationaryState

variable {N M:ℕ+}{Read Key I:Type}[Fintype I][Nonempty I][DecidableEq I]

/-- Literal actual original OLD first ordinary measurement state;
the genuine prior I and G are empty. No prior hard-two or fictitious
stationary-moment coefficient. -/
def actualOldBareFirstMeasuredStationaryState
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (forest:ActualAuxiliaryForestPaths N.val)
    (incIn:ActualStationaryAxisIncidence N)(incOut:ActualStationaryAxisIncidence M)
    (priorC3:Key→ActualOrdinaryClassicalC3Record N)
    (σin σout:ℝ)(lo hi:ℝ)
    (η K a:ℝ)
    (readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read):
    ActualOldMeasuredStationaryState N M Read Key I :=
  ⟨actualOldBareFirstStationaryTemplate step hNM row data cutF cutC forest
       incIn priorC3 η K a readX readC,
    incIn,actualOldBareStationaryScalarTensor,σin,incOut,σout,lo,hi⟩

variable {P:ℕ+}{PrevRead PrevKey PrevI:Type}
  [Fintype PrevI][Nonempty PrevI][DecidableEq PrevI]

/-- Actual adjacent old measured source. Prior T is genuinely
previous old state on P→N. The next physical predictor/row/forest,
new priorC3, and complete physical read lists are the ACTUAL original
current selected gauge source. No freedom to refit prior Gin/Rin,
change input cut, choose different gauge/spin lists or change
incoming scalar metric. -/
def actualOldNextMeasuredStationaryState
    (prev:ActualOldMeasuredStationaryState P N PrevRead PrevKey PrevI)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutC:Paper.Lattice M)(forest:ActualAuxiliaryForestPaths N.val)
    (priorC3:Key→ActualOrdinaryClassicalC3Record N)
    (incOut:ActualStationaryAxisIncidence M)(σout:ℝ)(lo hi:ℝ)
    (η K a:ℝ)
    (readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read):
    ActualOldMeasuredStationaryState N M Read Key I where
  template:=
    { common:=
        { gaugeHs:=prev.gaugeOut
          gaugeStep:=step
          spinHs:=actualSmoothHistoryFromGauge432 prev.gaugeOut
          spinStep:=actualSmoothStepFromGauge432 step
          width_eq:=rfl
          hNM:=hNM
          row:=row
          data:=data
          cutF:=prev.template.common.cutC
          cutC:=cutC
          forest:=forest
          priorC3:=priorC3
          Gin:=prev.Gout
          η:=η
          K:=K
          a:=a
          readX:=readX
          readC:=readC }
      spinHistory_eq:=rfl
      spinStep_eq:=rfl }
  incIn:=prev.incOut
  Rin:=prev.Rout
  σin:=prev.σout
  incOut:=incOut
  σout:=σout
  lo:=lo
  hi:=hi

end Step17Source.Occupied.Marked
