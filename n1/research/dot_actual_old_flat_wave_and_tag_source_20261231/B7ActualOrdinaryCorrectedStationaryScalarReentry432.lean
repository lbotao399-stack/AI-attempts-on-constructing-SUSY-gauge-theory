import B7ActualOrdinaryPriorStationaryMeasuredGraphReentry432
import ActualStationaryScalarHav432
import ActualHeldStationaryScalarRole432

/-! Original ordinary corrected scalar Iin uses W, not a separately
extended raw X, and is evaluated in its own previous centered chart.
Actual previous numerical tensor and full history metric are genuine
registered sources, not obtained by this definition. The present
native Jcl donor is the actual hard-two-start gauge history. The old
Wilson-start problem must use its own verified metric-matched donor,
not merely pass the same list here. Current Iout,
relative compression Log and raw nonlinear Scl remain distinct.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedOrdinaryPrior
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.CorrectedOrdinary
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix

variable {N M:ℕ+}{Read:Type}

/-- Actual incoming scalar on physical corrected W evaluated in OWN
previous standard chart, with exact original prior root-to-current
parent map. gaugeIn is the true prior gauge history of the selected
hard-two-start target; no old Wilson vs hard2 initial symbol substitution. -/
def actualOrdinaryPriorMeasuredScalarOnW
    (step:ActualOrdinaryHistoryStep)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (gaugeIn:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (W:Paper.GaugeField N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N)):
    PathMatrix (Slot M) (Slot M) :=
  let oldW := priorCenteredField cutF W
  let Iin := actualStationaryScalarAveragedIout inc Rin gaugeIn σin
    oldW cutF 1 a keepR keepJ
  actualOrdinaryScalarToParent Iin step.L cutF cutC

/-- Outgoing current matched scalar uses the repaired Ustar on its new
standard coarse chart exactly once; root cutC is the physical author
slot lookup. Current gauge history is literally prior history followed
by the SAME actual step (gauge fold fine-to-coarse). -/
def actualOrdinaryCurrentMeasuredR
    (step:ActualOrdinaryHistoryStep)(cutC:Paper.Lattice M)
    (inc:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)
    (Ustar:Paper.GaugeField M)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc)):
    PathMatrix (Slot M) (Slot M) :=
  actualStationaryScalarAveragedRBank inc Rout
    (actualCenteredCoarseField M cutC Ustar) cutC step.L a keepR

def actualOrdinaryCurrentMeasuredJcl
    (step:ActualOrdinaryHistoryStep)(cutC:Paper.Lattice M)
    (gaugeIn:List ActualOrdinaryHistoryStep)(σout:ℝ)
    (Ustar:Paper.GaugeField M)(a:ℝ)
    (keepJ:Finset (ActualFirstStationaryUnitRootKey M)):
    PathMatrix (Slot M) (Slot M) :=
  actualStationaryScalarAveragedJBank (gaugeIn++[step]) σout
    (actualCenteredCoarseField M cutC Ustar) cutC step.L a keepJ

/-- Original signed positive scalar with distinct Iin, one actual
measured uf, same physical relative Log and raw nonlinear Scl.
No beta, no repeated flat compression normalizer. -/
def actualOrdinaryCorrectedStationaryScalar
    (inc:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)
    (R Jcl Log Scl Iin:PathMatrix (Slot M) (Slot M)):
    PathMatrix (Slot M) (Slot M) :=
  addPath
    (actualStationaryPositiveScalarPath432 R Jcl Log Scl
      (actualStationaryMeasuredUf inc Rout:ℂ))
    (scalePath (-1) Iin)

end Step17Source.Occupied.Marked.CorrectedOrdinaryPrior
