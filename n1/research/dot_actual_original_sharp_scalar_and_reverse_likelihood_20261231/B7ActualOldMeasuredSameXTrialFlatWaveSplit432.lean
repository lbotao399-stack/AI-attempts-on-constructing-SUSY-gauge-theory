import B7ActualOldOrdinarySameXMeasuredHeldFiniteFamilies432

/-! Exact actual old physical trial-wave-flat extraction required
by original variable Schedule step §2 (7), Normalization (5).
Existing measured sameXAll subtracts zero-wave flat λ0. This
client uses the SAME held chart and the same complete contour
path shape, and re-separates flat trial ω−flat zero once,
before wave-fit regular-array estimate. No independent fit or
reconstructed physical field. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
open Matrix
open scoped BigOperators Matrix

variable {N M:ℕ+}{Read Key J I R FineCell CoarseCell:Type}
  [Fintype J][Nonempty J][DecidableEq J][Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)
variable (hcut:A.cut=T.common.cutF)
variable (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=N.val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)
variable (readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (incOut:ActualStationaryAxisIncidence M)(wave:ℂ)(z:A.used→ℝ)

local notation "B0" => actualMeasuredOldOrdinarySameXAll A T hcut U gf gc CF CC fitF fitC
    aF aC d0 χ readVs incOut wave z

/-- Actual trial flat contour, with precisely the same cut,
history, centered read shape and zero stationary input bank
as the existing B0.flatContour. Only trial wave changes. -/
def actualMeasuredOldOrdinaryTrialFlatContour432:
    ActualRootContourPathFamily (SpinCompression N M) Read:=
  let p:=B0.located
  let rX:=T.common.readX ∘ actualCenteredFineRead N T.common.spinStep.L A.cut
  let rC:=T.common.readC ∘ actualCenteredCoarseRead M T.common.cutC
  let g0:=T.common.Gin.incomingBank T.common.spinStep p.X p.cutX rX T.common.a
  actualOrdinaryCumulativeContour T.common.spinHs T.common.spinStep
    (fun _=>1) (fun _=>1) p.cutX p.cutC T.common.η T.common.K T.common.a
    rX rC (g0.scale 0) wave

/-- Only replace the subtraction baseline, not the current
raw/fine, independent Vstar, contour, Wick/Graph or cuts.
Exact raw-to-flat shape is the existing actual path roster
(the same structural shapes with changed wave coefficient). -/
def actualMeasuredOldOrdinaryTrialFlatExtracted432:
    ActualOrdinaryCumulativeHeldBundle N M Read:=
  {B0 with
    flatContour:=actualMeasuredOldOrdinaryTrialFlatContour432 A T hcut U gf gc CF CC
      fitF fitC aF aC d0 χ readVs incOut wave z
    contourShape:=fun _=>Equiv.refl _}

/-- Flat trial minus flat zero at the exact same actual current
raw path index. This is the scalar moved once to the original
normalization ledger. Summing the FULL convergent path series
(or actual kept part plus its own controlled tail) gives the
finite flat λ_ω(1,1)−λ_0(1,1). No absolute pathwise bound
substitutes for that signed sum. -/
def actualMeasuredOldOrdinaryTrialFlatDelta432
    (lo hi:ℝ)(i:SpinCompression N M)(p:(B0.contour.bank 0).Path i i):ℂ:=
  let Bω:=actualMeasuredOldOrdinaryTrialFlatExtracted432 A T hcut U gf gc CF CC
    fitF fitC aF aC d0 χ readVs incOut wave z
  actualRootLogPathCoeff Bω.flatContour lo hi i (Bω.contourShape i p) -
    actualRootLogPathCoeff B0.flatContour lo hi i (B0.contourShape i p)

/-- Exact original change of scalar baseline before the wave
fit. The raw current contour is unchanged, so this is a
pointwise identity of actual matched contour paths. -/
theorem actualMeasuredOldOrdinaryTrialFlatSplit432
    (lo hi:ℝ)(i:SpinCompression N M)(p:(B0.contour.bank 0).Path i i):
    B0.rootLog lo hi i p=
      (actualMeasuredOldOrdinaryTrialFlatExtracted432 A T hcut U gf gc CF CC
        fitF fitC aF aC d0 χ readVs incOut wave z).rootLog lo hi i p+
      actualMeasuredOldOrdinaryTrialFlatDelta432 A T hcut U gf gc CF CC
        fitF fitC aF aC d0 χ readVs incOut wave z lo hi i p:=by
  simp only [ActualOrdinaryCumulativeHeldBundle.rootLog,actualRootLogPathDifference,
    actualMeasuredOldOrdinaryTrialFlatDelta432,actualMeasuredOldOrdinaryTrialFlatExtracted432]
  ring

end Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
