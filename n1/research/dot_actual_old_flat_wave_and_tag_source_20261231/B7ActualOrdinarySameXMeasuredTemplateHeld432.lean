import ActualOrdinaryStationaryMeasuredFromPhysical432
import ActualOrdinaryCumulativeHeldPhysical432
import ActualStationaryScalarHav432

/-! Actual ordinary SAME-X alternative with one original true
stationary measured template and one actual held selected chart.
Reuse the actual native existing SameXAll/comparison source,
not our distinct W/raw-X relative-frame alternative. The measured
template is the actual hard-two-start native ordinary source; old
Wilson-start requires its own actual measured gauge template and
metric (not a list substitution). No native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked.MeasuredOrdinaryHeld
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
open OriginalActualCompletePathMatrix948
open Paper.ActualAuthorGeneratedExteriorRead432
open Matrix
open scoped BigOperators Matrix

variable {N M:ℕ+}{Read Key J I R FineCell CoarseCell:Type}
  [Fintype J][Nonempty J][DecidableEq J]
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (T:ActualOrdinaryStationaryPhysicalTemplate N M Read Key J)

/-- Same actual selected chart, measured stationary output computed
from the original full ordinary physical template (gauge/spin history,
actual stationary predictor/forest, prior C3 and prior Gin), rather
than supplying arbitrary Gout. Its cut must be the exact same cut as
the actual held chart. The genuine source roster/fit/numerical price
receipt must also identify T and A as this selected history. -/
def actualMeasuredOrdinarySameXAll
    (_hcut:A.cut=T.cutF)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)
    (readVs:(Paper.Lattice N×Fin 4)→List Read)
    (incOut:ActualStationaryAxisIncidence M)
    (wave:ℂ)(z:A.used→ℝ):ActualOrdinaryCumulativeHeldBundle N M Read :=
  A.sameXAll T.spinHs T.spinStep T.cutC U gf gc CF CC fitF fitC
    aF aC d0 χ T.forest T.η T.K T.a T.readX readVs T.readC
    T.Gin (T.measuredGraphData incOut) wave z

/-- The complete outgoing stationary R tensor uses actual same
ordinary X0/W0, prior G and measured INCOMING R/I (nonempty at
ordinary stages), not the first -log lambda tensor. -/
def actualMeasuredOrdinaryRout
    (σin:ℝ)(incIn:ActualStationaryAxisIncidence N)
    (Rin:ActualStationaryScalarTensor N)(lo hi:ℝ):
    ActualStationaryScalarTensor M :=
  T.measuredRout2 σin incIn Rin lo hi

/-- Physical same-chart scalar ledger. B must be from
actualMeasuredOrdinarySameXAll above, not an arbitrary independent
bundle. Prior Iin uses exactly the genuine incoming measured tensor
and prior gauge history, current R/J the same measured template and
its actual new step. Scl is the original raw full nonlinear action
on physical U, with its genuine complete root keys. No independent
normalizer or duplicate compression log. -/
def actualMeasuredOrdinarySameXScalar
    (B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (σin σout:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (incOut:ActualStationaryAxisIncidence M)(lo hi:ℝ)
    (keepRin:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJin:Finset (ActualFirstStationaryUnitRootKey N))
    (keepRout:Finset (ActualFirstStationaryScalarRootKey incOut))
    (keepJout:Finset (ActualFirstStationaryUnitRootKey M))
    (keepLog:Finset (ActualOrdinaryCompressionLogKey B))
    (Scl:PathMatrix (Slot M) (Slot M)):
    PathMatrix (Slot M) (Slot M) :=
  let Iin := actualOrdinaryIncomingScalarOnXHav T.spinStep B T.cutF T.cutC
    T.gaugeHs σin incIn Rin T.a keepRin keepJin
  actualOrdinaryCumulativeScalarCompleteHav T.spinStep B T.cutC
    (T.gaugeHs++[T.gaugeStep]) σout incOut (T.measuredRout2 σin incIn Rin lo hi)
    T.a lo hi keepRout keepJout keepLog Iin Scl

/-- Direct selected actual scalar client. KeepLog belongs to the
literal same measured physical held bundle at this z. Scl retains
its own actual raw physical source. No independently supplied B. -/
def actualMeasuredOrdinarySelectedScalar
    (hcut:A.cut=T.cutF)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)
    (readVs:(Paper.Lattice N×Fin 4)→List Read)
    (incOut:ActualStationaryAxisIncidence M)
    (wave:ℂ)(z:A.used→ℝ)
    (σin σout:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (lo hi:ℝ)
    (keepRin:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJin:Finset (ActualFirstStationaryUnitRootKey N))
    (keepRout:Finset (ActualFirstStationaryScalarRootKey incOut))
    (keepJout:Finset (ActualFirstStationaryUnitRootKey M))
    (keepLog:Finset (ActualOrdinaryCompressionLogKey
      (actualMeasuredOrdinarySameXAll A T hcut U gf gc CF CC fitF fitC
        aF aC d0 χ readVs incOut wave z)))
    (Scl:PathMatrix (Slot M) (Slot M)):
    PathMatrix (Slot M) (Slot M) :=
  actualMeasuredOrdinarySameXScalar T
    (actualMeasuredOrdinarySameXAll A T hcut U gf gc CF CC fitF fitC
      aF aC d0 χ readVs incOut wave z)
    σin σout incIn Rin incOut lo hi keepRin keepJin keepRout keepJout keepLog Scl

/-- True physical reads of the current measured scalar bank. The
prior Iin root was sent from its own old centered chart to the actual
current parent: its key retains the exact old fine root and path.
The same fixed geometry is used to recover each read. Raw Scl has its
own original raw coarse field/test decoder and is not read on Ustar. -/
def actualMeasuredOrdinarySameXScalarReads
    (B:ActualOrdinaryCumulativeHeldBundle N M Read)
    (σin σout:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (incOut:ActualStationaryAxisIncidence M)(lo hi:ℝ)
    (keepRin:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJin:Finset (ActualFirstStationaryUnitRootKey N))
    (keepRout:Finset (ActualFirstStationaryScalarRootKey incOut))
    (keepJout:Finset (ActualFirstStationaryUnitRootKey M))
    (keepLog:Finset (ActualOrdinaryCompressionLogKey B))
    (Scl:PathMatrix (Slot M) (Slot M))
    (rCl:∀i j,Scl.Path i j→List Read)
    (i j:Slot M)
    (p:(actualMeasuredOrdinarySameXScalar T B σin σout incIn Rin
      incOut lo hi keepRin keepJin keepRout keepJout keepLog Scl).Path i j):
    List Read :=
  let ro := T.spinReadC
  let c:Paper.Lattice N:=fun _=>(((T.spinStep.L-1)/2:ℕ):ZMod N.val)
  let oldRead:ActualStationaryLink N→List Read := fun e=>T.spinReadX (e.1+c,e.2)
  match p with
  | .inl (.inl (.inl (.inl k)))=>actualStationaryScalarHRead incOut keepRout ro k.val
  | .inl (.inl (.inl (.inr k)))=>actualStationaryUnitHRead keepJout ro k.val
  | .inl (.inl (.inr k))=>
      (B.contour.bank 0).reads k.val.val.1 k.val.val.1 k.val.val.2
  | .inl (.inr k)=>rCl i j k
  | .inr k=>
      match k.val.2 with
      | .inl p=>actualStationaryScalarHRead incIn keepRin oldRead p.val
      | .inr p=>actualStationaryUnitHRead keepJin oldRead p.val

end Step17Source.Occupied.Marked.MeasuredOrdinaryHeld
