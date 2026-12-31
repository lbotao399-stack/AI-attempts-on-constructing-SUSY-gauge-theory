import Step05ActualFirstCompoundWindowsNativeReindex432
import ActualFirstAllChannelMeasuredAffineTable432
import ActualOccupiedHeldPhysicalRepairPair432

/-! Literal original first held physical chart from the exact same
measured protected table and compound windows. Copy is computed
first, then actual physical rows and native coordinate transport.
No replacing Ubar after rows. Geometry/selection/physical
protected root/branch/mean/collar contracts remain source tasks. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
variable {N M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

/-- Actual Paper-facing copy for the protected table, from precisely
the same original native W as the held chart. -/
def actualFirstOriginalCopiedPaper432
    (step:ActualOrdinaryHistoryStep)(cutF:Paper.Lattice (N*2))
    (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(W:Paper.GaugeField M):
    Paper.GaugeField (N*2):=
  actualNativeFieldToPaper (N*2) cutF
    (actualFirstCompoundNativeCopy432 step.L cutF cutN (sourceConfig M cutOut W))

variable {I Seed:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype Seed]
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val

/-- Exact original measured selected native chart. T must be the
actual table of this literal copied physical field. Q is computed
from the same table's identity-channel normalized group mean,
not supplied as independent array. Actual signed covariance
receipt and original nonflat root selection remain explicit. -/
def actualFirstMeasuredHeldNativeChart432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (cutOut centerOut:Paper.Lattice M)
    (W:Paper.GaugeField M)
    (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1)
      (actualFirstOriginalCopiedPaper432 step cutF cutN cutOut W))
    (hUnit:∀b:B,∃u:Paper.SU2,u.val=
      actualFirstMeasuredReferencePredictorMatrix432 N M T actualFirstIdentityChannel432 b)
    (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(v:ActualPhysicalRowScalars)
    (R radius:ℕ)(weight:H→ℝ)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:FineLink N→Bool)
    (rawFrozen:FineCol N→ℝ)
    (used:Finset (ActiveCol N M step.L sites cutN r tree))
    (UF:Config (N*2).val)(frozen:Link (N*2).val→Bool)
    (unused:ActiveCol N M step.L sites cutN r tree→ℝ)(y:ℝ)(hy:0<y):
    ActualFirstHeldPhysicalCoordinates N
      (ActiveCol N M step.L sites cutN r tree) (AffineSlot F B H):=
  let w:=compoundWindows N M step.L sites cutN r tree radius
  let A:=actualFirstMeasuredSelectedRowsFromTable432 N M hc sc v
    cutF cutOut centerOut W R weight T hUnit sites r tree rawFrozen
  actualFirstNativeHeldFromRegistered432 step.L cutF cutN (sourceConfig M cutOut W)
    w A used UF frozen unused y hy

/-- The actual same copied field enters both the physical
protected reference table and the resulting held chart. -/
theorem actualFirstOriginalCopiedPaper_reentry432
    (step:ActualOrdinaryHistoryStep)(cutF:Paper.Lattice (N*2))
    (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(W:Paper.GaugeField M):
    sourceConfig (N*2) cutF (actualFirstOriginalCopiedPaper432 step cutF cutN cutOut W)=
      actualFirstCompoundNativeCopy432 step.L cutF cutN (sourceConfig M cutOut W):=
  actualNativeFieldToPaper_reindex (N*2) cutF _

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstOriginalCopiedPaper_reentry432
