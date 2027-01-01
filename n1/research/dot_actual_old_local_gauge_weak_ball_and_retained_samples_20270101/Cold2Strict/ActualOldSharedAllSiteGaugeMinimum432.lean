import ActualOldWeakSharedBankPhysicalComplete432
import ActualOldWeakSharedBankStationary432

/-! Arbitrary original shared-site table of actual compact
global minima is transported through one genuine physical gauge.
No re-selection, no weak criterion enlarged, no rough inverse H
or predictor nonzero. This covers all sites incl actual rough. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators
set_option maxHeartbeats 400000
noncomputable section
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T0:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)
variable (U:Config N.val)(g:Site N.val→SU2)
local notation "root" y=>fineCenter L hL hNM y
local notation "W" y=>actualOrderedFrameTable (root y) T0.lift (T0.order y)

def actualOldSharedAllSiteGaugeTable432:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I):=
  {T0 with z:=fun y=>actualOldFrameLogGauge432 (g (root y)) (T0.z y)}

local notation "Tg" => actualOldSharedAllSiteGaugeTable432 N M L J T0 hL hNM g

theorem actualOldSharedAllSiteGaugeMinimum432(y:Site M.val)
    (hm:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (W y)) (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun c=>T0.z y (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U (W y)) (fun _=>1/24) q):
    ∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 (actualOldJetGaugeField432 g U) (W y))
      (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>(Tg).z y (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 (actualOldJetGaugeField432 g U) (W y))
        (fun _=>1/24) q:=by
  let u:=g (root y)
  let P:=actualOldOrderedCompactBasedPair432 U (W y)
  let Pg:=actualOldOrderedCompactBasedPair432 (actualOldJetGaugeField432 g U) (W y)
  let h:=fun i:I=>actualFrameExpGroup (fun c=>T0.z y (i,c))
  have hP:actualOldPairGauge432 (fun _:I=>u) P=Pg:=by
    funext i j o
    unfold actualOldPairGauge432 P Pg u
    rw [actualOldOrderedCompactBasedGauge432]
  have hh:actualOldFrameGauge432 (fun _:I=>u) u h=
      (fun i=>actualFrameExpGroup (fun c=>(Tg).z y (i,c))):=by
    funext i
    change u*h i*u⁻¹=actualFrameExpGroup (fun c=>actualOldFrameLogGauge432 u (T0.z y) (i,c))
    change u*actualFrameExpGroup (fun c=>T0.z y (i,c))*u⁻¹=
      actualFrameExpGroup (actualOldRootColorRotate432 u (fun c=>T0.z y (i,c)))
    exact (actualOldCompactExpGauge432 u (fun c=>T0.z y (i,c))).symm
  have hmin:=actualOldTotalCostGaugeMinimum432 (fun _:I=>u) u P (fun _=>1/24) h hm
  rw [hP,hh] at hmin
  exact hmin

theorem actualOldSharedAllSiteGaugeMeanZero432(y:Site M.val)
    (hm:∀c:Fin 3,∑i:I,T0.z y (i,c)=0)(c:Fin 3):
    ∑i:I,(Tg).z y (i,c)=0:=by
  change ∑i:I,actualOldFrameLogGauge432 (g (root y)) (T0.z y) (i,c)=0
  unfold actualOldFrameLogGauge432 actualOldRootColorRotate432
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,hm,mul_zero]
  simp

theorem actualOldSharedAllSiteGaugeStationary432(y:Site M.val)
    (hs:actualFrameY U (W y) 0 (T0.z y)=0):
    actualFrameY (actualOldJetGaugeField432 g U) (W y) 0 ((Tg).z y)=0:=by
  have hz:actualOldFrameInputGauge432 g (0:ActualFrameInput N.val)=0:=by
    funext p
    simp [actualOldFrameInputGauge432,actualOldRootColorRotate432]
  have hh:=actualOldOriginalFrameYGauge432 g U 0 (W y) (T0.z y)
    (fun i=>actualOrderedRouteEndpoint (root y) (T0.order y) (T0.lift i))
    (fun i j o=>actualOrderedRelativeEndpoint (root y) o (T0.lift i) (T0.lift j))
    (actualOldFrameObjectiveFrameDiff432 (actualOldJetGaugeField432 g U) (W y) _ _)
  rw [hz,hs] at hh
  have h0:actualOldFrameLogGauge432 (g (root y)) (0:FrameVec I)=0:=by
    funext p
    simp [actualOldFrameLogGauge432,actualOldRootColorRotate432]
  change actualFrameY (actualOldJetGaugeField432 g U) (W y) 0 ((Tg).z y)=
    actualOldFrameLogGauge432 (g (root y)) 0 at hh
  rwa [h0] at hh
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSharedAllSiteGaugeMinimum432
#print axioms Step17Source.Occupied.HardTwo.actualOldSharedAllSiteGaugeStationary432
