import ActualOldNativeRawBondReadsFromPhysicalCenter432
import ActualOldNativeLiteralT0OwnerWeakRouteBounds432
import ActualOldNativeAffineSignedCenteredParent432
import ActualOldNativeSignedStoredPredecessorRadiusCore432
import ActualOldNativeAllChannelLiteralT0432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851
noncomputable section
set_option quotPrecheck false
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
local notation "AA"=>ActualOldNativeT0AxialTag432 step.L step.J
local notation "BB"=>ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (order:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)(δF δQ Cn:ℝ)
local notation "H"=>ActualOldNativeAffineChannel432
local notation "T"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "K"=>step.L+8*actualOldNativeT0Radius432 step.L step.J
local notation "G" h=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h)
  (fun (_:XuGap.ActualFiniteSU2OverlapU01.Site M.val) (x:ActualOldNativeT0AxialTag432 step.L step.J)=>x) (fun (_:Link M.val) (x:ActualOldNativeT0BondTag432 step.L step.J)=>x.val)
  (fun _=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
/-- Complete true raw success rosters on both the physical original
stored coarse predecessor and its signed reference read. One fixed
parent ball of radius 2K/L+4 contains both, accounting for the actual
negative stored tail. No evaluated zero support. -/
theorem actualOldNativeAnnularLiteralT0NoiseReadRadius432(h:H)(e:Link M.val)
    (hOdd:step.L%2=1)(hL:2≤step.L):
    let x:=actualOldNativeAffineSignedSite432 h e.1
    let D:=2*(K/step.L)+4
    (∀f∈actualOldNativeRawGoodBondReads432 (G idH) (actualOldNativeAffineSignedStored432 h e),
      dist (toNativeSite x) (nativeCenteredParent (m:=M.val) step.L f.1)≤(D:ℝ))∧
    (∀f∈actualOldNativeRawGoodBondReads432 (G h) e,
      dist (toNativeSite x) (nativeCenteredParent (m:=M.val) step.L
        (actualOldNativeAffineSignedStored432 h f).1)≤(D:ℝ)):=by
  intro x D
  obtain ⟨hLK,_,hLift,hPLen,hRLen⟩:=actualOldNativeLiteralT0OwnerWeakRouteBounds432 (hNM:=hNM) order
  have hparent(z:XuGap.ActualFiniteSU2OverlapU01.Site N.val):toNativeSite (physicalParent (m:=M.val) step.L z)=nativeCenteredParent step.L z:=by
    funext j
    exact fromNativeSiteCoord _ j
  constructor
  · intro f hf
    have hnear:=actualOldNativeSignedStoredPredecessorRadius432 (M:=M) h e
    have hh:=actualOldNativeRawBondReadsFromPhysicalCenter432 (hNM:=hNM) (T idH)
      (fun (_:XuGap.ActualFiniteSU2OverlapU01.Site M.val) (a:ActualOldNativeT0AxialTag432 step.L step.J)=>a) (fun (_:Link M.val) (b:ActualOldNativeT0BondTag432 step.L step.J)=>b.val)
      (fun _=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
      x (actualOldNativeAffineSignedStored432 h e) 1 D K hnear (by unfold D;omega)
      hLK hLift hPLen hRLen f hf
    change (nativeSupDist _ _:ℝ)≤(D:ℝ)
    have hn:nativeSupDist (toNativeSite x) (nativeCenteredParent (m:=M.val) step.L f.1)≤D:=(Finset.mem_filter.mp hh).2
    exact_mod_cast hn
  · intro f hf
    let B:=2*(K/step.L)+3
    have hh:=actualOldNativeRawBondReadsFromPhysicalCenter432 (hNM:=hNM) (T h)
      (fun (_:XuGap.ActualFiniteSU2OverlapU01.Site M.val) (a:ActualOldNativeT0AxialTag432 step.L step.J)=>a) (fun (_:Link M.val) (b:ActualOldNativeT0BondTag432 step.L step.J)=>b.val)
      (fun _=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
      e.1 e 0 B K (by rw [nativeSupSelf]) (by unfold B;omega)
      hLK hLift hPLen hRLen f hf
    have hn:nativeSupDist (toNativeSite e.1) (nativeCenteredParent (m:=M.val) step.L f.1)≤B:=(Finset.mem_filter.mp hh).2
    rw [←hparent] at hn
    have hs: nativeSupDist (toNativeSite x)
        (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1))≤B:=by
      have h0:=(actualOldNativeAffineSignedSupDistLe432 h e.1 (physicalParent (m:=M.val) step.L f.1)).trans hn
      rw [←actualOldNativeAffineSignedCenteredParent432 step.L hOdd step.hL hNM h f.1,hparent] at h0
      exact h0
    have hpred:=actualOldNativeSignedStoredPredecessorRadius432 (M:=N) h f
    have hpr:=actualOldNativeWeakCenteredParentDist432 step hNM 1
      (actualOldNativeAffineSignedSite432 h f.1) (actualOldNativeAffineSignedStored432 h f).1 hpred
    have hpr':nativeSupDist (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1))
      (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h f).1)≤1:=by
      have hdiv:1/step.L=0:=Nat.div_eq_of_lt (by omega)
      simpa [hdiv] using hpr
    change (nativeSupDist _ _:ℝ)≤(D:ℝ)
    have hw: nativeSupDist (toNativeSite x)
        (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h f).1)≤D:=
      (actualOldNativeWeakSupTriangle432 _ _ _).trans ((add_le_add hs hpr').trans (by unfold B D;omega))
    exact_mod_cast hw
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularLiteralT0NoiseReadRadius432
