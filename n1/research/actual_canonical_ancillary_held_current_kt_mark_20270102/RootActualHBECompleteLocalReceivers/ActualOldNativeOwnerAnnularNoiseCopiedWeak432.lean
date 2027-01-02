import ActualOldNativeOwnerLocalCoarseEq106Reads432
import ActualOldNativeAnnularLiteralT0NoiseReadRadius432
import ActualOldNativeCommonFrameHeldCopyWeakBall432
import ActualOldNativeAffineSignedReplicaCommute432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
   XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerUnionReserve851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualChosenSeedSector851 XuGap.ActualCompulsoryOwnerFinal851 XuGap.ActualSelectedEnergyRoster851 XuGap.NativeSchwartz XuGap.ActualU1GaugeAdmissionU01
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
local notation "AA"=>ActualOldNativeT0AxialTag432 step.L step.J
local notation "BB"=>ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)(δF δQ Cn:ℝ)
local notation "T"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
local notation "Gh" h=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h)
  (fun (_:XuGap.ActualFiniteSU2OverlapU01.Site M.val) (x:ActualOldNativeT0AxialTag432 step.L step.J)=>x) (fun (_:Link M.val) (x:ActualOldNativeT0BondTag432 step.L step.J)=>x.val)
  (fun _=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
local notation "K"=>step.L+8*actualOldNativeT0Radius432 step.L step.J
local notation "D"=>(2*(K/step.L)+4:ℕ)
include hNM
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
variable (V Qbar:Config M.val)(cut:ℕ)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
local notation "Bad"=>actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut
local notation "sites0"=>generatedSeedSites Xbar step.L id Sf Sn Bad
/-- The actual old all-corner Bad roster, not an assumed weak patch,
supplies a single physical rectangle gauge at the mapped annular
noise anchor, simultaneously for copied fine links and coarse
links. The same literal signed rectangle gives the reference read. -/
theorem actualOldNativeOwnerAnnularNoiseCopiedWeak432
    (r:ℝ)(hr:0≤r)(o:originalFullSeedComponent851 sites0 r)(h:H)(e:Link M.val)
    (hOdd:step.L%2=1)(hL:2≤step.L)(htc:0≤v.tc)
    (hP:2*D+2<M.val)(hBudget:((D+2:ℕ):ℝ)≤2*r)
    (hOut:outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o)
      (actualOldNativeOwnerNoiseAnchor432 h e)=true):
    let x:=actualOldNativeAffineSignedSite432 h e.1
    let Vh:=actualOldNativeAffineSignedField432 V h
    let g:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 x D) V
    let gh:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 e.1 D) Vh
    let gf:=fun y:XuGap.ActualFiniteSU2OverlapU01.Site N.val=>g (physicalParent (m:=M.val) step.L y)
    let ghf:=fun y:XuGap.ActualFiniteSU2OverlapU01.Site N.val=>gh (physicalParent (m:=M.val) step.L y)
    let δ:=6*v.tc*(2*(D:ℝ)+2)
    (∀f∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite x) D,
      chord (actualOldLocalGaugeField432 gf Ubar f)≤δ)∧
    (∀f∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite e.1) D,
      chord (actualOldLocalGaugeField432 ghf (actualOldNativeAffineSignedField432 Ubar h) f)≤δ)∧
    chord (actualOldLocalGaugeField432 gh Vh e)≤δ:=by
  intro x Vh g gh gf ghf δ
  have hFull:nativeFullH200Mask sites0 r o (toNativeSite x)=true:=by
    cases hu:nativeFullH200Mask sites0 r o (toNativeSite x) with
    | true=>rfl
    | false=>
      change outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o) (toNativeSite x)=true at hOut
      simp [outerOwner,hu] at hOut
  have hInner:actualInnerUnionMask sites0 r o (toNativeSite x)=false:=by
    cases hu:actualInnerUnionMask sites0 r o (toNativeSite x) with
    | false=>rfl
    | true=>
      change outerOwner (actualInnerUnionMask sites0 r o) (nativeFullH200Mask sites0 r o) (toNativeSite x)=true at hOut
      simp [outerOwner,hu] at hOut
  have hV(y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(hy:nativeSupDist (toNativeSite x) (toNativeSite y)≤D+2):
      ∀i j:Fin 4,chord (plaquetteGroup V y i j)≤v.tc:=by
    have hn:dist (toNativeSite x) (toNativeSite y)≤2*r:=by
      change (nativeSupDist _ _:ℝ)≤2*r
      exact (show (nativeSupDist (toNativeSite x) (toNativeSite y):ℝ)≤((D+2:ℕ):ℝ) by exact_mod_cast hy).trans hBudget
    have hsite:toNativeSite (fromNativeSite (toNativeSite y))=toNativeSite y:=by
      funext j
      exact fromNativeSiteCoord _ j
    have hh:=actualOldNativeOwnerLocalCoarseEq106Reads432 S step row v Ubar V Qbar cut Sf Sn r hr htc o idH
      (toNativeSite x) hFull hInner y (by simpa [actualOldNativeAffineIdentityChannel432,actualOldNativeAffineSignedSite432,hsite] using hn)
    rw [actualOldNativeAffineSignedFieldIdentity432 V] at hh
    exact hh
  have hVh(y:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(hy:nativeSupDist (toNativeSite e.1) (toNativeSite y)≤D+2):
      ∀i j:Fin 4,chord (plaquetteGroup Vh y i j)≤v.tc:=by
    have hdist:dist (toNativeSite x) (toNativeSite (actualOldNativeAffineSignedSite432 h y))≤2*r:=by
      change (nativeSupDist _ _:ℝ)≤2*r
      exact (show (nativeSupDist (toNativeSite x) (toNativeSite (actualOldNativeAffineSignedSite432 h y)):ℝ)≤((D+2:ℕ):ℝ) by
        exact_mod_cast ((actualOldNativeAffineSignedSupDistLe432 h e.1 y).trans hy)).trans hBudget
    exact actualOldNativeOwnerLocalCoarseEq106Reads432 S step row v Ubar V Qbar cut Sf Sn r hr htc o h
      (toNativeSite x) hFull hInner y hdist
  have h0:=actualOldNativeCommonFrameHeldCopyWeakBall432 (N:=N) (M:=M) step hNM x D hP V v.tc htc hV
  have h1:=actualOldNativeCommonFrameHeldCopyWeakBall432 (N:=N) (M:=M) step hNM e.1 D hP Vh v.tc htc hVh
  refine ⟨?_,?_,?_⟩
  · intro f hf
    simpa only [gf,g,δ] using h0.1 f hf
  · intro f hf
    rw [actualOldNativeAffineSignedReplicaCommute432 step.L step.hL hOdd hNM h V]
    simpa only [ghf,gh,δ] using h1.1 f hf
  · have he : e∈actualOldCoarseWeakSet432 (toNativeSite e.1) D := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change nativeSupDist (toNativeSite e.1) (toNativeSite e.1)≤D
      rw [nativeSupSelf]
      omega
    simpa only [gh,δ] using h1.2 e he
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerAnnularNoiseCopiedWeak432
