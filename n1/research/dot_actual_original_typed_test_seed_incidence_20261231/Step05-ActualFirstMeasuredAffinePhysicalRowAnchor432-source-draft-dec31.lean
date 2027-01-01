import ActualFirstAllChannelMeasuredAffineTable432
import Step05ActualSelectedWeightedGramFromMixedRows432

/-! Literal physical row anchor in original raw cut after actual
signed stored pull. Do NOT transform compound parent naively
through even hard reflection: use actual transformed raw stored
link and recompute original true parent. Noise anchor uses actual
shared reference root, actual odd hard fine image. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01
variable (N M:ℕ+)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "F" => RegisteredFace (N*2).val
local notation "B" => RegisteredBond M.val
local notation "H" => ActualFirstSignedChannel432
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutFine:Paper.Lattice (N*2))(cutN centerMID:Paper.Lattice N)
variable (Ucopy:Paper.GaugeField (N*2))
variable (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN centerMID Ucopy)

/-- Exact chosen physical positive stored read anchor for each
original channel row. For the noise it is the first raw half
from the true record left root, not an unrelated coarse site. -/
def actualFirstMeasuredAffineRowStoredAnchor432
    (a:AffineSlot F B H):FineLink N:=
  actualFirstSignedFineStoredAt432 N a.1 centerMID
    (match a.2 with
    | .inl (p,_,_) => (siteEquiv (N*2) cutFine p.1,orderedFaceAxis p.2 0)
    | .inr (b,_) =>
      let D:=T.data a.1 b
      (Paper.fineSite (siteEquiv N cutN D.rootL),D.axis))

def actualFirstMeasuredAffineRowParentAnchor432
    (a:AffineSlot F B H):NativeSite M.val:=
  compoundNativeParent N M step.L cutN
    (actualFirstMeasuredAffineRowStoredAnchor432 N M step hNM cutFine cutN centerMID Ucopy T a).1

def actualFirstMeasuredAffineRowColumnDist432
    (a:AffineSlot F B H)(q:FineCol N):ℝ:=
  dist (actualFirstMeasuredAffineRowParentAnchor432 N M step hNM cutFine cutN centerMID Ucopy T a)
    (compoundNativeParent N M step.L cutN q.1.1)

/-- Exact mixed-row triangle with actual physical anchor, no
false reflected even-parent covariance. The remaining true
transported path/patch support radius and row price are the
actual coefficient source, not inferred from this triangle. -/
theorem actualFirstMeasuredAffineMixedTriangle432
    (a:AffineSlot F B H)(i j:FineCol N):
    dist (compoundNativeParent N M step.L cutN i.1.1)
      (compoundNativeParent N M step.L cutN j.1.1)≤
      actualFirstMeasuredAffineRowColumnDist432 N M step hNM cutFine cutN centerMID Ucopy T a i+
      actualFirstMeasuredAffineRowColumnDist432 N M step hNM cutFine cutN centerMID Ucopy T a j:=by
  unfold actualFirstMeasuredAffineRowColumnDist432
  rw [dist_comm
    (actualFirstMeasuredAffineRowParentAnchor432 N M step hNM cutFine cutN centerMID Ucopy T a)
    (compoundNativeParent N M step.L cutN i.1.1)]
  exact dist_triangle _ _ _

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstMeasuredAffineMixedTriangle432
