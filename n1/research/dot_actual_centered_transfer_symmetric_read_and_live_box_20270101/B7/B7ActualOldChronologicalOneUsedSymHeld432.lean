import B7ActualOldChronologicalOneUsedStageTotal432
import B7ActualOldHistorySymFiniteSelectedWickRead432
import ActualOldHistorySymmetricHeldFromRHS432
import ActualOrdinaryCumulativeHeldPhysical432

/-! Exact actual measured old Sym history one-Used worker.
The frozen measured G1/G2 tensors and all six incidence/key
fields are copied literally into the new complete symmetric
history type. Old carrier below is field-only reentry for the
existing scalar/graph ledger (no old unsym calculation issued).
Raw A, direct X, independent Vs/P1, repaired Us, fixed cuts,
wave and actual same trial flat contours unchanged. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{Read J I Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

def actualOldMeasuredPhysicalStationaryCopy432 {P:ℕ+}(G:ActualOrdinaryStationaryData P):
    ActualOldHistoryPhysicalStationary432 P:=
  ⟨G.inc,G.key1,G.key2,G.decode1,G.decode2,G.G1,G.G2⟩

/-- Existing graph/closed scalar consumer carrier, copied
from the TRUE symmetric numerical result with each dependent
path field intact. This does not recompute a single old
unsym graph or compression coefficient. -/
def actualOldSymHeldLegacyCarrier432(B:ActualOldHistoryHeldBundle432 N M Read):
    ActualOrdinaryCumulativeHeldBundle N M Read:=
  ⟨B.rawFine,⟨B.located.X,B.located.Vstar,B.located.Ustar,B.located.cutX,B.located.cutC⟩,
    B.wick,B.graph,B.contour,B.flatContour,B.contourShape⟩

theorem actualOldSymHeldLegacyRootLogEq432(B:ActualOldHistoryHeldBundle432 N M Read)
    (lo hi:ℝ)(i:SpinCompression N M)(p:(B.contour.bank 0).Path i i):
    (actualOldSymHeldLegacyCarrier432 B).rootLog lo hi i p=B.rootLog lo hi i p:=rfl

variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C"=>S.source.measured.template.common
local notation "Tree"=>actualOldMeasuredPhysicalTree432 S
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Used"=>actualOldChronologicalComponentUsed432 S sites r Sraw Zreads
local notation "A"=>actualOldChronologicalOneUsedChartTotal432 S V T v cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy
variable (Vs:(Used→ℝ)→Config N.val)(Us:Config M.val)
variable (d0:ℝ)(χ:ℝ→ℝ)(readVs:(Paper.Lattice N×Fin 4)→List Read)(ω:ℂ)
local notation "Gin"=>actualOldMeasuredPhysicalStationaryCopy432 C.Gin
local notation "Gout"=>actualOldMeasuredPhysicalStationaryCopy432
  (S.source.measured.template.measuredGraphData S.source.measured.incOut)

def actualOldChronologicalOneUsedSymBundle432(z:Used→ℝ):ActualOldHistoryHeldBundle432 N M Read:=
  actualOldHistorySymHeldFromRHS432 C.spinHs C.spinStep C.cutF C.cutC C.η C.K C.a
    C.readX readVs C.readC Gin Gout (A.rawNative z) (Vs z) Us d0 χ C.forest ω

def actualOldChronologicalOneUsedSymLegacyCarrier432(z:Used→ℝ):ActualOrdinaryCumulativeHeldBundle N M Read:=
  actualOldSymHeldLegacyCarrier432
    (actualOldChronologicalOneUsedSymBundle432 S V T v cut sites r Sraw Zreads
      UF dchart cfrozen χfrozen unused y hy Vs Us d0 χ readVs ω z)

local notation "B"=>actualOldChronologicalOneUsedSymBundle432 S V T v cut sites r Sraw Zreads
  UF dchart cfrozen χfrozen unused y hy Vs Us d0 χ readVs ω
local notation "rX"=>C.readX ∘ actualCenteredFineRead N C.spinStep.L C.cutF
local notation "rVs"=>readVs ∘ actualCenteredFineRead N C.spinStep.L C.cutF
local notation "rC"=>C.readC ∘ actualCenteredCoarseRead M C.cutC
local notation "g0" z=>Gin.incomingBank C.spinStep (B z).located.X (B z).located.cutX rX C.a

variable (agree:(Used→ℝ)→Read→Prop)
variable (hX:∀z e,(∀b∈rX e,agree z b)→(B 0).located.X e=(B z).located.X e)
variable (hVs:∀z e,(∀b∈rVs e,agree z b)→(B 0).located.Vstar e=(B z).located.Vstar e)
variable (hUs:∀z e,(∀b∈rC e,agree z b)→(B 0).located.Ustar e=(B z).located.Ustar e)
variable (hGin:∀z,ActualCountablePathReadAgreement432 (g0 0) (g0 z) (agree z))

/-- Same actual complete symmetric physical history shape and
read agreement for the fixed same held chart. No arbitrary hW
or separately supplied sharp free-end comparison. The actual
previous stationary read agreement must use the true copied
G tensor source and complete per-label paths. -/
def actualOldChronologicalOneUsedSymWickRead432(z:Used→ℝ):
    ActualPhysicalWickReadAgreement432 (B 0).wick (B z).wick (agree z):=
  actualOldHistorySymActualSharpWickRead432 C.spinHs C.spinStep
    (B 0).located.X (B z).located.X (B 0).located.Vstar (B z).located.Vstar
    (B 0).located.Ustar (B z).located.Ustar (B 0).located.cutX (B 0).located.cutC
    C.η C.K C.a rX rVs rC (hX z) (hVs z) (hUs z) (g0 0) (g0 z) (hGin z) ω

end
end Step17Source.Occupied.Marked
