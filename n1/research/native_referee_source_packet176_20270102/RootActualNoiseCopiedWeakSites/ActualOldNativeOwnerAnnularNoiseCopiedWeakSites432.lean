import ActualOldNativeOwnerAnnularNoiseCopiedWeak432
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
variable (Bad:Finset (NativeSite M.val))
variable (sites0:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite M.val))
/-- The actual old all-corner Bad roster, not an assumed weak patch,
supplies a single physical rectangle gauge at the mapped annular
noise anchor, simultaneously for copied fine links and coarse
links. The same literal signed rectangle gives the reference read. -/
theorem actualOldNativeOwnerAnnularNoiseCopiedWeakSites432
    (hBadEq:Bad=actualOldNativeOutputBadSites432 S step row v Ubar Ubar V Qbar cut)
    (hSites:sites0=generatedSeedSites Xbar step.L id Sf Sn Bad)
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
  subst Bad
  subst sites0
  exact actualOldNativeOwnerAnnularNoiseCopiedWeak432 (hNM:=hNM) S row v V Qbar cut Sf Sn
    r hr o h e hOdd hL htc hP hBudget hOut
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerAnnularNoiseCopiedWeakSites432
