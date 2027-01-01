import ActualOldRectWeakRawSiteOK432
import ActualOldSignedBoxChosenOwner432
import ActualOldLocalH1LiveSite432
import ActualOldSignedBoxOwnerMasks432

/-! Actual one-corner fallback eligibility: selected raw physical likelihood
only when actual chosen seed near corner; elsewhere same owner's live H300
fine profiles force actual strict local rawSiteOK. No global hElig.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.NativeSchwartz
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualReplicaParent851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeOwnerFineCount851
noncomputable section
open scoped BigOperators
variable {N M:ℕ+}{It:Type}[Fintype It][Nonempty It][DecidableEq It]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "I" => Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=RegisteredComplement M.val)
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=It) step hNM cutF V)
local notation "Lift" => (T.sites actualFirstIdentityChannel432).lift
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
variable (X0 Xh:I)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
variable (hFine0:∀q,X0.fx q=q.1 ∧ X0.fμ q=orderedFaceAxis q.2 0 ∧ X0.fν q=orderedFaceAxis q.2 1)
variable (hFineh:∀q,Xh.fx q=q.1 ∧ Xh.fμ q=orderedFaceAxis q.2 0 ∧ Xh.fν q=orderedFaceAxis q.2 1)
variable (hU:Xh.U=actualOldOrdinarySignedNativeField432 N cutF X0.U h)
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
local notation "sites" => generatedSeedSites X0 step.L (fun x=>x) Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent sites r)(C0:originalFullSeedComponent851 sites r)
variable (hr:0≤r)(hAC:A∈actualInnerOwnersOfFull sites r C0)
variable (covered:Site N.val→Bool)(active:Link N.val→Bool)
local notation "Pr" => ActualOldOwnerProfileKey432 F B N.val
local notation "queries" => generatedProfileRows sites r C0
  actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 X0 step.L covered active)
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(bad:Site N.val→Bool)(rlink:Link N.val→ℝ)
variable (hLive:∀l∈queries,actualOldOwnerProfileValue432 X0 χ rho δ W cchart Sf Sn covered bad active rlink l≠0)
variable (ht:0<X0.t)(hδ:0<δ)(hχ:∀u,4≤u→χ u=0)
variable (p K:ℕ)(eP:It≃ActualOldFramePatchIndex432 p)
variable (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=Lift i)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
variable (a0:Site M.val→TagA)(b0:Link M.val→TagB)
-- The literal transformed raw tag receipt transfers site likelihood
-- from the physical key on X0 to the actual chart key on Xh.
variable (hLikTransport:∀y,rawReverseLikelihood432 G Xh.U a b (toNativeSite y,none)=
  rawReverseLikelihood432 G X0.U a0 b0 (actualOldSignedCoarseAnchor432 cutC h y,none))
variable (hLikLive:∀l∈generatedLikelihoodRows sites r C0 actualOldReverseLikelihoodAnchors432,
  rawReverseLikelihood432 G X0.U a0 b0 l≠0)

theorem actualOldSignedLocalFrameEligibility432
    (hp:0<p)(hpn:p≤N.val)(hSize:p≤K*step.L)
    (hodd:2*((step.L-1)/2)=step.L-1)(hR:(K+2:ℕ)≤r)
    (hsmall:96*(p:ℝ)^10*(2*δ*X0.t)<δF)
    (x:NativeSite M.val)(hx:actualInnerMask sites r A x=true)
    (y:Site M.val)(hd:dist x (actualOldSignedCoarseAnchor432 cutC h y)≤297*r):
    ¬rawSiteOK432 G Xh.U y→rawSiteEligible432 G Xh.U y (a y):=by
  classical
  let ω:=actualOldSignedCoarseAnchor432 cutC h y
  by_cases hnear:∃s:actualChosenSeeds Sf Sn Bad,∃z∈sites s,dist ω z≤r
  · obtain ⟨s,z,hz,hnear⟩:=hnear
    intro hFail
    let y0:=actualOldSignedNativeOrientedStart432 cutC h y
    have hkey:(ω,none)∈generatedLikelihoodRows sites r C0 actualOldReverseLikelihoodAnchors432:=
      actualOldLocalH1OwnSite432 sites r A C0 hr hAC x y0 hx s z hz hnear (hd.trans (by linarith))
    have hN:=hLikLive _ hkey
    rw [←hLikTransport y] at hN
    exact actualOldRawH1NonzeroEligible432 G Xh.U a b y hN hFail
  · have hFace:∀f:ActualOldRectInternalSortedFace432 p,
        chord (plaquetteGroup Xh.U (actualOldFramePatchSite432
          (fineCenter step.L step.hL hNM y) p f.val.1) f.val.2.1 f.val.2.2)≤2*δ*X0.t:=by
      intro f
      let q:=actualOldRectInternalFaceRead432 (fineCenter step.L step.hL hNM y) p f
      let q0:=actualOldSignedNativeFace432 cutF h q
      let z:=actualOldSignedFineAnchor432 (M:=M) step.L cutF h q.1
      have hbox:nativeSupDist (nativeCenteredParent (m:=M.val) step.L q.1) (toNativeSite y)≤K+2:=
        actualOldCoarseBoxParentRadius432 step.L p K step.hL hNM hSize y f.val.1
      have hz:dist ω z≤r:=by
        unfold ω z actualOldSignedCoarseAnchor432 actualOldSignedFineAnchor432
        rw [actualOldSignedNativeCenteredParent432 step.L step.hL hNM hodd,actualOldSignedNativeCoordRead432]
        rw [nativeSupSymm] at hbox
        exact (by exact_mod_cast (actualOldNativeSignedDistUpper432 h _ _).trans hbox).trans hR
      have hi:z∈physicalFineIncident X0 step.L q0:=actualOldSignedFineOrientedIncident432 X0 cutF h hFine0 step.L q
      have hnot:q0∉Sf:=by
        intro hs
        let seed:actualChosenSeeds Sf Sn Bad:=⟨.inl q0,by simp [actualChosenSeeds,hs]⟩
        exact hnear ⟨seed,z,hi,hz⟩
      let l:Pr:=.inl q0
      have hquery:l∈queries:=by
        unfold generatedProfileRows
        apply actualOldInnerNearbyMandatory432 sites r A hr C0 hAC x z hx
          actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 X0 step.L covered active) l
        · exact hi
        · simp [l,actualOldOwnerProfileKind432,OriginalShortMandatoryKind851.radius]
          linarith [dist_triangle x ω z,dist_comm z x]
      have hsm:smallProfile χ (δ*X0.t) (chord (X0.fineGroup q0))≠0:=by
        intro he
        exact hLive l hquery (by simp [l,actualOldOwnerProfileValue432,hnot,he])
      have hbnd:=actualSmallProfileUpper χ (δ*X0.t) _ (mul_pos hδ ht) hχ hsm
      rw [←actualOldRegisteredSignedFineChord432 X0 Xh cutF h hFine0 hFineh hU q] at hbnd
      simpa [q,actualOldRectInternalFaceRead432,Input.fineGroup,hFineh,actualOldSortedFacePlaneAxis432,mul_assoc] using hbnd
    have hok:=actualOldRawSharedWeakSiteOK432 T axialDecode member decode δF δQ Cn p eP hLift hp hpn
      Xh.U y (2*δ*X0.t) (by positivity) hsmall hFace
    exact fun hf=>(hf hok).elim

end
end Step17Source.Occupied.Marked
