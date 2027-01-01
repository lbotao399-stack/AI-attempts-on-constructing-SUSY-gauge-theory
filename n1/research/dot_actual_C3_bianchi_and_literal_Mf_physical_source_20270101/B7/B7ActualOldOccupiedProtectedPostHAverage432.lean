import B7ActualOldOccupiedSignedRelativeInput432
import B7ActualOldColorPathGaugeAlgebra432
import ActualOldHistorySymmetricPhysicalBand432
import ActualStationaryScalarHav432

/-! Actual original H-average of COMPLETE new protected
occupied exponent. Distinct from already encoded symmetric
full sign P0/P1/H, stationary R/J/G and color Haar. The
actual transformed protected geometric source is a typed
bank (actual same A fields transformed before protection).
No extra stationary reality average or graph improper sign
on scalar. Graph anti-linear physical action is complexified
from the actual real source by conjugating argument before
adjoint. Native source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
noncomputable section
variable {M:ℕ+}{Read:Type}
variable (anchor:Paper.Lattice M)

/-- Actual affine signed transformation fixing the common
physical root. All ordered transformed support/read paths
must use this same translation (fine centered lift L t). -/
def actualOldProtectedPostRootTranslation432(h:ActualStationaryHChannel):Paper.Lattice M:=
  anchor-actualStationaryHSpatial h 0 anchor

theorem actualOldProtectedPostRootFixed432(h:ActualStationaryHChannel):
    actualStationaryHSpatial h (actualOldProtectedPostRootTranslation432 anchor h) anchor=anchor:=by
  funext i
  unfold actualOldProtectedPostRootTranslation432 actualStationaryHSpatial
  simp
  abel

variable (G:ActualStationaryHChannel→ℂ→ActualCountableColorPath (SpinSite M) (SpinSite M) Read)

/-- Actual original improper graph particle-hole action:
−adjoint, then physical spin/spatial push. NO second reality
average, NO full sign-kernel parity-only replacement.
G h is the genuine protected graph on actual pulled fields,
with already pulled AP cut/read map. Holomorphic extension
uses G(h,conj ω) beneath adjoint, not conjugating the
analytic wave factor at fixed argument. -/
def actualOldProtectedPostChannelGraph432(h:ActualStationaryHChannel)(ω:ℂ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  let P:=if actualStationaryHImproper h then (G h (star ω)).adj.scale (-1) else G h ω
  actualStationarySpinSpatialPush h (actualOldProtectedPostRootTranslation432 anchor h) P

/-- Actual finite H average keeps each original transformed
geometric path label with actual finite spin sums. The path
bank and read registry are fixed geometrically before the
physical gas; no numeric zero deletion. -/
def actualOldProtectedPostGraphAverage432(ω:ℂ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  let P:=fun h=>actualOldProtectedPostChannelGraph432 anchor G h ω
  {Path:=fun i j=>Σh:ActualStationaryHChannel,(P h).Path i j,
   coeff:=fun i j p=>(1/(384:ℂ)) • (P p.1).coeff i j p.2,
   lift:=fun i j p=>(P p.1).lift i j p.2,
   reads:=fun i j p=>(P p.1).reads i j p.2,
   weight:=fun i j p=>(P p.1).weight i j p.2,
   weight_nonneg:=fun i j p=>(P p.1).weight_nonneg i j p.2}

/-- Preserve one closed scalar physical root and its canonical
spin/color slot. Scalar already traced and not transformed
as a graph leg. h maps pulled site back to actual fixed root
coordinates using original signed root map. -/
def actualOldProtectedPostScalarPullSlot432(h:ActualStationaryHChannel)(cut:Paper.Lattice M):
    Slot M→Slot M:=
  fun i=>
    let p:Paper.Component M:=(slotEquiv M).symm i
    let x:=actualCenteredCoarseCoord M cut p.1
    let y:=actualStationaryHSpatialInv h
      (actualOldProtectedPostRootTranslation432 anchor h) x
    slotEquiv M (y+actualCenteredCoarseShift M cut,p.2)

/-- Physical scalar root reindex is performed in the same
actual centered chart as all old graph/contour endpoints. -/
theorem actualOldProtectedPostScalarPullCentered432(h:ActualStationaryHChannel)
    (cut:Paper.Lattice M)(i:Slot M):
    (actualCoarseCenteredSlot cut
      (actualOldProtectedPostScalarPullSlot432 anchor h cut i)).1.1=
      actualStationaryHSpatialInv h (actualOldProtectedPostRootTranslation432 anchor h)
        (actualCoarseCenteredSlot cut i).1.1:=by
  simp [actualOldProtectedPostScalarPullSlot432,actualCoarseCenteredSlot,
    actualSpinSlotSplit,actualCenteredCoarseCoord]

variable (S:ActualStationaryHChannel→ℂ→PathMatrix (Slot M) (Slot M))
variable (cut:Paper.Lattice M)

/-- Complete actual scalar on each pulled physical field
already has the original root/old-history/contour/Scl shape.
Its signed H push is scalar reindex, never extra spin,
adjoint sign, volume or beta. -/
def actualOldProtectedPostScalarAverage432(ω:ℂ):PathMatrix (Slot M) (Slot M) where
  Path i j:=Σh:ActualStationaryHChannel,(S h ω).Path
    (actualOldProtectedPostScalarPullSlot432 anchor h cut i)
    (actualOldProtectedPostScalarPullSlot432 anchor h cut j)
  finite i j:=by
    letI:∀h:ActualStationaryHChannel,Fintype ((S h ω).Path
      (actualOldProtectedPostScalarPullSlot432 anchor h cut i)
      (actualOldProtectedPostScalarPullSlot432 anchor h cut j)):=
      fun h=>(S h ω).finite _ _
    infer_instance
  coef i j p:=(1/(384:ℂ))*(S p.1 ω).coef
    (actualOldProtectedPostScalarPullSlot432 anchor p.1 cut i)
    (actualOldProtectedPostScalarPullSlot432 anchor p.1 cut j) p.2
  weight i j p:=(S p.1 ω).weight _ _ p.2
  weight_nonneg i j p:=(S p.1 ω).weight_nonneg _ _ p.2

variable (rS:∀h ω,ActualPathReadRegistry432 (S h ω) Read)

/-- Every true scalar copy retains its actual complete pulled
physical reads. The union of actual geometry/guard metadata
must enter each original transformed post support before
component selection. No generated new numerical read here. -/
def actualOldProtectedPostScalarAverageReads432(ω:ℂ):
    ActualPathReadRegistry432 (actualOldProtectedPostScalarAverage432 anchor S cut ω) Read:=
  fun i j p=>rS p.1 ω
    (actualOldProtectedPostScalarPullSlot432 anchor p.1 cut i)
    (actualOldProtectedPostScalarPullSlot432 anchor p.1 cut j) p.2

end
end Step17Source.Occupied.Marked
