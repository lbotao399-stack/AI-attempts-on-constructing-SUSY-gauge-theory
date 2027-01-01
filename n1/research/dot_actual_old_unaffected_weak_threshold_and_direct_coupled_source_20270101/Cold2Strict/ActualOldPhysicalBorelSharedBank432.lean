import ActualOldPhysicalBorelFrameRead432
import ActualOldSharedProtectedSiteGeometryCore432

/-! Original shared physical T on ALL actual sites with Borel
frame coordinates on each fixed genuine geometry. One actual
frame per site, common lift/member/order. Weak price requires
only existence of true local gauge, never measurable choice. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators
set_option maxHeartbeats 500000
set_option profiler true
set_option maxRecDepth 5000
noncomputable section
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T0:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "root" y=>fineCenter L hL hNM y
local notation "W" y=>actualOrderedFrameTable (root y) T0.lift (T0.order y)


def actualOldPhysicalBorelSharedBank432(y:Site M.val):
    ActualOldPhysicalBorelFrameBank432 (root y) T0.lift (T0.order y):=
  actualOldPhysicalBorelFrameBank432 (root y) T0.lift (T0.order y)

def actualOldPhysicalBorelSharedRead432(U:Config N.val)(y:Site M.val):FrameVec I:=
  actualOldPhysicalBorelFrameRead432 (root y) T0.lift (T0.order y)
    (actualOldPhysicalBorelSharedBank432 N M L J T0 hL hNM y) U

def actualOldPhysicalBorelSharedTable432(U:Config N.val):ActualFirstSharedProtectedSiteTable432 N M L J (I:=I):=
  {T0 with z:=actualOldPhysicalBorelSharedRead432 N M L J T0 hL hNM U}

theorem actualOldPhysicalBorelSharedReadMeasurable432:
    Measurable (actualOldPhysicalBorelSharedRead432 N M L J T0 hL hNM):=
  measurable_pi_iff.mpr (fun y=>actualOldPhysicalBorelFrameReadMeasurable432 (root y) T0.lift
    (T0.order y) (actualOldPhysicalBorelSharedBank432 N M L J T0 hL hNM y))

theorem actualOldPhysicalBorelSharedStationary432(U:Config N.val)(y:Site M.val):
    actualFrameY U (W y) 0 ((actualOldPhysicalBorelSharedTable432 N M L J T0 hL hNM U).z y)=0:=
  actualOldPhysicalBorelFrameReadStationary432 (root y) T0.lift (T0.order y)
    (actualOldPhysicalBorelSharedBank432 N M L J T0 hL hNM y) U

theorem actualOldPhysicalBorelSharedMinimum432(U:Config N.val)(y:Site M.val):
    ∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (W y)) (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun a=>(actualOldPhysicalBorelSharedTable432 N M L J T0 hL hNM U).z y (i,a)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U (W y)) (fun _=>1/24) q:=
  actualOldPhysicalBorelFrameReadMin432 (root y) T0.lift (T0.order y)
    (actualOldPhysicalBorelSharedBank432 N M L J T0 hL hNM y) U

theorem actualOldPhysicalBorelSharedWeakCap432(U:Config N.val)(y:Site M.val)
    (g:Site N.val→SU2)(ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 (actualOldJetGaugeField432 g U)
      (W y) i j o)≤ε):
    ∀i a,|actualOldFrameLogGauge432 (g (root y))
      ((actualOldPhysicalBorelSharedTable432 N M L J T0 hL hNM U).z y) (i,a)|≤actualOldCompactWeakLogBound432 I ε:=
  actualOldPhysicalBorelFrameReadWeakCap432 (root y) T0.lift (T0.order y)
    (actualOldPhysicalBorelSharedBank432 N M L J T0 hL hNM y) U T0.r0 g ε hε hW
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBorelSharedReadMeasurable432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBorelSharedStationary432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBorelSharedMinimum432
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBorelSharedWeakCap432
