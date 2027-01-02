import ActualOldNativeAllChannelRawLValueLocal432
import ActualOldNativeRegisteredValueReadRadius432
import ActualOldNativeSignedCopiedParentReadRadius432
import ActualOldNativeSharedRawFullReadRadius432
import ActualOldNativeAllChannelAnchorInject432
/-! Actual original L primitive field-read radius, with complete
physical cut contour and all signed copied predictor reads. The q
prefactor is bounded by its actual same row column query radius. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
variable {N M:ℕ+}
local instance b1LReadRadiusN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1LReadRadiusM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1LReadRadiusMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "IR"=>ActualOldNativeAllChannelInputRow432 N M
local notation "Col"=>ActualOldDirectCol432 N
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1LReadRadiusNE:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "y"=>actualOldNativeAllChannelRowAnchor432 N M step.L
local notation "x"=>actualOldNativePhysicalColumnAnchor432 N M step.L

def actualOldNativeRawLPhysicalValueRadius432(step:ActualOrdinaryHistoryStep)(cut P:ℕ)(B:ℝ):ℝ:=
  max B (max ((cut+5:ℝ)/step.L+1) ((2*((step.L+8*P)/step.L)+3:ℕ)+2))

include hNM in
theorem actualOldNativeSignedDFReadReachFromFine432(h:H)(f u:RegisteredFace N.val)(R:ℕ)
    (hu:nativeSupDist (toNativeSite f.1) (toNativeSite u.1)≤R)(e:Link M.val)
    (he:e∈actualOldNativeSignedDFCoarseReads432 step h u):
    dist (nativeCenteredParent step.L (actualOldNativeAffineSignedSite432 h f.1)) (toNativeSite e.1)≤(R+5:ℝ)/step.L+1:=by
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp he
  have hp:l∈actualRouteReads u.1 (nativeSelectedFaceRoute (orderedFaceAxis u.2 0) (orderedFaceAxis u.2 1)):=by
    simpa [actualOldOrdinaryFacePotential432,actualOldRouteStoredLinksEq432] using hl
  have htail:nativeSupDist (toNativeSite u.1) (toNativeSite l.1)≤4:=by
    simpa [nativeSelectedFaceRoute] using actualOldNativeWeakReadRadius432 u.1 _ l hp
  have hd: nativeSupDist (toNativeSite f.1) (toNativeSite l.1)≤R+4:=by
    have ht:=dist_triangle (toNativeSite f.1) (toNativeSite u.1) (toNativeSite l.1)
    change (nativeSupDist _ _:ℝ)≤(nativeSupDist _ _:ℝ)+(nativeSupDist _ _:ℝ) at ht
    have htN:nativeSupDist (toNativeSite f.1) (toNativeSite l.1)≤nativeSupDist (toNativeSite f.1) (toNativeSite u.1)+nativeSupDist (toNativeSite u.1) (toNativeSite l.1):=by exact_mod_cast ht
    exact htN.trans (Nat.add_le_add hu htail)
  have h:=actualOldNativeSignedCopiedStoredReadRadius432 step hNM h f.1 l (R+4) hd
  convert h using 1 <;> push_cast <;> ring

theorem actualOldNativeRawLCoarseValueReadRadius432(cut P:ℕ)(B:ℝ)(hB:0≤B)(hOdd:step.L%2=1)
    (hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))(rr:IR)(q:Col)(hq:dist (y rr) (x q)≤B)(e:Link M.val)
    (he:e∈actualOldNativeRawLCoarseValueReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn cut rr q):
    dist (y rr) (toNativeSite e.1)≤actualOldNativeRawLPhysicalValueRadius432 step cut P B:=by
  classical
  rcases rr with ⟨h,rr⟩
  rcases rr with ⟨f,i,c⟩|⟨z,c⟩
  · have houter:((cut:ℝ)+5)/step.L+1≤actualOldNativeRawLPhysicalValueRadius432 step cut P B:=
      (le_max_left _ _).trans (le_max_right _ _)
    by_cases hi:i=0
    · have h0:e∈actualOldNativeSignedDFCoarseReads432 step h f:=by simpa [actualOldNativeRawLCoarseValueReads432,hi] using he
      exact (actualOldNativeSignedDFReadReachFromFine432 (hNM:=hNM) h f f cut (by rw [nativeSupSelf];omega) e h0).trans houter
    · simp only [actualOldNativeRawLCoarseValueReads432,hi,if_false] at he
      rcases Finset.mem_union.mp he with he|he
      · obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp he
        have hr:=actualOldNativeSignedCopiedStoredReadRadius432 step hNM h f.1 l cut
          (actualOldNativeCutCanonicalPathReadRadius432 cut f.1 l hl)
        exact hr.trans ((by gcongr <;>norm_num : (cut+1:ℝ)/step.L+1≤(cut+5:ℝ)/step.L+1).trans houter)
      · obtain ⟨u,hu,he⟩:=Finset.mem_biUnion.mp he
        exact (actualOldNativeSignedDFReadReachFromFine432 (hNM:=hNM) h f u cut
          (actualOldNativeCutReachedSiteRadius432 cut f.1 u.1 (Finset.mem_filter.mp hu).2) e he).trans houter
  · change e∈actualOldNativeSignedDQFullCoarseReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn h z q at he
    rcases Finset.mem_insert.mp he with rfl|he
    · have hp:toNativeSite (physicalParent (m:=M.val) step.L q.1.1)=x q:=by funext i;exact fromNativeSiteCoord _ i
      rw [hp]
      exact hq.trans (le_max_left _ _)
    · obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp he
      have hR: nativeSupDist (toNativeSite z.1) (nativeCenteredParent (m:=M.val) step.L l.1)≤2*((step.L+8*P)/step.L)+3:=
        Finset.mem_filter.mp ((actualOldNativeSharedRawFullReadRadius432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn z P (hLift h)).2 hl) |>.2
      exact (actualOldNativeSignedCopiedParentReadRadius432 step hNM hOdd h z.1 l _ hR).trans ((le_max_right _ _).trans (le_max_right _ _))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedDFReadReachFromFine432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLCoarseValueReadRadius432
