import ActualFirstSamePatchMeasuredRawMean432
import ActualOldCompactWeakStationaryFromGivenMin432
import ActualOldNativeRawSelectedFrameFromBasedLogs432

/-! Source candidate: actual measured reference table is generated
from same raw patch. Use small compact minimum logs on precisely
selected weak endpoints; outside, stationary values only and no
numeric derivative claim. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualPredictorTrueMean851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutN centerMID:Paper.Lattice N)(Ucopy:Paper.GaugeField (N*2))
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
local notation "V" h => sourceConfig N cutN
  (Paper.fermionLinks (actualFirstReferenceUcopy432 N centerMID Ucopy h))
local notation "root" y => fineCenter step.L step.hL hNM y
local notation "W" h y => actualOldOrderedCompactBasedPair432 (V h)
  (actualOrderedFrameTable (root y) T.lift (T.order y))

/-- The physical selected weak endpoint set is from the literal
active parent and determinant read roster, not tested by current
numeric derivative value. -/
variable (selected:H→Finset(Site M.val))(ε:ℝ)
variable (hε:0≤ε)(hsmall:actualOldCompactWeakLogBound432 I ε<Real.pi)
variable (hWeak:∀h y,y∈selected h→∀i j o,chord (W h y i j o)≤ε)

def actualFirstSamePatchWeakLogWitness432 (h:H)(y:Site M.val)(hy:y∈selected h):
    {z:FrameVec I // (∀p:FrameSlot I,|z p|≤actualOldCompactWeakLogBound432 I ε) ∧
      (∀c:Fin 3,∑i:I,z (i,c)=0) ∧
      (∀q:I→SU2,totalCost (W h y) (fun _=>1/24)
        (fun i=>actualFrameExpGroup (fun c=>z (i,c)))≤
        totalCost (W h y) (fun _=>1/24) q) ∧
      actualFrameY (V h) (actualOrderedFrameTable (root y) T.lift (T.order y)) 0 z=0} := by
  classical
  let Q:=actualOldCompactStationaryAllWitness432 (V h) (root y) T.lift (T.order y)
  apply Classical.choice
  obtain ⟨c,z,_,hb,hm,hmin,hs⟩:=actualOldCompactWeakStationaryFromGivenMin432
    (V h) (root y) T.lift (T.order y) ε hε (hWeak h y hy) hsmall T.r0
    (fun i=>actualFrameExpGroup (fun d=>Q.z (i,d))) Q.minimum
  exact ⟨⟨z,hb,hm,hmin,hs⟩⟩

def actualFirstSamePatchStrictSignedTable432 (h:H):
    ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I) := by
  classical
  exact {T with z:=fun y=>if hy:y∈selected h then
    (actualFirstSamePatchWeakLogWitness432 step hNM cutN centerMID Ucopy T selected ε hε hsmall hWeak h y hy).val
    else (actualOldCompactStationaryAllWitness432 (V h) (root y) T.lift (T.order y)).z}

local notation "S" => actualFirstSamePatchStrictSignedTable432 step hNM cutN centerMID Ucopy T selected ε hε hsmall hWeak

theorem actualFirstSamePatchStrictStationary432 (h:H)(y:Site M.val):
    actualFrameY (V h) (actualOrderedFrameTable (root y) T.lift (T.order y)) 0 ((S h).z y)=0 := by
  classical
  by_cases hy:y∈selected h
  · simpa [actualFirstSamePatchStrictSignedTable432,hy] using
      (actualFirstSamePatchWeakLogWitness432 step hNM cutN centerMID Ucopy T selected ε hε hsmall hWeak h y hy).property.2.2.2
  · simp [actualFirstSamePatchStrictSignedTable432,hy,
      (actualOldCompactStationaryAllWitness432 (V h) (root y) T.lift (T.order y)).stationary]

def actualFirstSamePatchStrictMeasuredReference432 :
    ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN centerMID Ucopy :=
  actualFirstSharedMeasuredReferenceTable432 step hNM cutN centerMID Ucopy S
    (actualFirstSamePatchStrictStationary432 step hNM cutN centerMID Ucopy T selected ε hε hsmall hWeak)

theorem actualFirstSamePatchStrictSelectedMin432 (h:H)(y:Site M.val)(hy:y∈selected h):
    (∀q:I→SU2,totalCost (W h y) (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun c=>(S h).z y (i,c)))≤
      totalCost (W h y) (fun _=>1/24) q) := by
  classical
  simpa [actualFirstSamePatchStrictSignedTable432,hy] using
    (actualFirstSamePatchWeakLogWitness432 step hNM cutN centerMID Ucopy T selected ε hε hsmall hWeak h y hy).property.2.2.1

variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (a:Site M.val→TagA)

/-- Selected actual measured small logs and the literal raw selected
frame on the same fixed geometry have the same physical rooted
frame. Hessian contract is the genuine compact weak source, not
arbitrary frame equality. This is a pointwise identity. -/
theorem actualFirstSamePatchStrictSelectedRoot432 (h:H)(y:Site M.val)(hy:y∈selected h)
    (hOK:rawSiteOK432 G (V h) y)
    (s:Set (FrameVec I))(hs:Convex ℝ s)
    (hbox:∀z:FrameVec I,(∀p:FrameSlot I,|z p|≤actualOldCompactWeakLogBound432 I ε)→z∈s)
    (hH:∀z∈s,‖actualFrameJacobian (V h) (actualOrderedFrameTable (root y) T.lift (T.order y)) 0 z-frameH0‖≤(1/2:ℝ))
    (i:I):
    rawSelectedFrame432 G (V h) a y i=
      actualFrameExpGroup (fun c=>-((S h).z y (T.r0,c)))*
      actualFrameExpGroup (fun c=>(S h).z y (i,c))*rawRoot432 G (V h) y i (T.order y) := by
  apply actualOldNativeRawSelectedFrameFromBasedLogs432 (hNM:=hNM) T axialDecode member decode
    δF δQ Cn a (V h) y ((S h).z y)
  · exact actualFirstSamePatchStrictSelectedMin432 step hNM cutN centerMID Ucopy T selected ε hε hsmall hWeak h y hy
  · exact hOK
  · intro f k hfr hkr hf hk
    exact actualOldNativeSharedRawRootedMinUnique432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn (V h) y (T.order y) ε hε (hWeak h y hy) hsmall s hs hbox hH f k hfr hkr hf hk

end Step17Source.Occupied.HardTwo
