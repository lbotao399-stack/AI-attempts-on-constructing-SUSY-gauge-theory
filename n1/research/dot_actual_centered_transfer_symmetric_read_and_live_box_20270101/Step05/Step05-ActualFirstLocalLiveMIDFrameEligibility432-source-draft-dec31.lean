import Step05ActualFirstLocalLiveH1MIDBox432
import Step05ActualFirstMIDRawWeakSiteOK432
import Step05ActualFirstHardMIDNativeTileChord432
import Step05ActualFirstRegisteredLocalOwnerLiveFinePr432
import ActualOldLocalChosenAnchorClosure432

/-! Exact original first locality split: H1 radius is ONE.
If a true seed is within r of the physical MID output
corner, same full live owner H1 forces fallback eligible.
Otherwise all raw physical hard tiles in its actual MID
frame rectangle have intact original H300 small profile,
so the actual rawSiteOK holds. No H1 radius inflation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualChosenSeedSector851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualInnerOwnerRefinement851 XuGap.NativeSchwartz
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
variable (N M:ℕ+)(cutN:Paper.Lattice N)(cutF:Paper.Lattice(N*2))
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {It:Type}[Fintype It][Nonempty It][DecidableEq It]
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=It))
local notation "Box" => (Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualFirstRawMIDTaggedGeometry432 N M step.L step.J T step.hL hNM
  axialDecode member decode δF δQ Cn
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "H" => ActualFirstSignedChannel432
local notation "idH" => actualFirstIdentityChannel432
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RB)(C:=C)(K:=K))
variable (Sf:Finset RF)(Sn:Finset RB)(Bad:Finset (NativeSite M.val))
local notation "Sites" => firstGeneratedSeedSites N M step.L cutF cutN X idH id Sf Sn Bad
variable (r:ℝ)(hr:0≤r)(A:ActualInnerComponent Sites r)
variable (o:originalFullSeedComponent851 Sites r)(hAo:A∈actualInnerOwnersOfFull Sites r o)
variable (regular:Finset(Link(N*2).val))
local notation "Pr" => ActualFirstOriginalPhysicalPr432 N RF RB regular
local notation "kind" => actualFirstOriginalPrKind432 N regular
local notation "anchors" => actualFirstOriginalPrAnchors432 N M step.L (X idH) cutF cutN regular
local notation "queries" => generatedProfileRows Sites r o kind anchors

theorem actualFirstLocalLiveMIDFrameEligibility432
    (U:Paper.GaugeField(N*2))(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hRaw:(X idH).U=sourceConfig (N*2) cutF U)
    (hF:∀q,(X idH).fx q=q.1∧(X idH).fμ q=orderedFaceAxis q.2 0∧(X idH).fν q=orderedFaceAxis q.2 1)
    (hLiveH1:∀l∈generatedLikelihoodRows Sites r o (actualFirstTagAnchors432 M),
      actualFirstRawTaggedLikelihood432 N M step.L step.J cutN T step.hL hNM
        axialDecode member decode δF δQ Cn U a b l≠0)
    (χ:ℝ→ℝ)(δ:ℝ)(hδ:0<δ)(ht:0<(X idH).t)(hχ:∀z,4≤z→χ z=0)
    (profile:Pr→ℂ)(hLive:∀l∈queries,profile l≠0)
    (hProfile:∀f:RF,f∉Sf→profile (.inl f)=
      (smallProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (p K0:ℕ)(hp:0<p)(hpn:p≤N.val)(hSize:p≤K0*step.L)(hR:((K0+2:ℕ):ℝ)≤r)
    (eP:It≃ActualOldFramePatchIndex432 p)
    (hLift:∀i,actualOldFramePatchOffset432 p (eP i)=T.lift i)
    (hsmall:96*(p:ℝ)^10*(8*δ*(X idH).t)<δF)
    (x:NativeSite M.val)(hx:actualInnerMask Sites r A x=true)
    (y:Site M.val)(hNear:dist x (toNativeSite y)≤297*r):
    ¬rawSiteOK432 G (actualFirstRawMIDConfig432 N cutN U) y→
      rawSiteEligible432 G (actualFirstRawMIDConfig432 N cutN U) y (a y):=by
  classical
  by_cases hSeed:∃s:actualChosenSeeds Sf Sn Bad,∃z∈Sites s,dist (toNativeSite y) z≤r
  · intro hFail
    exact actualFirstLocalLiveH1MIDBox432 N M step.L step.J cutN Sites r hr A o hAo
      T step.hL hNM axialDecode member decode δF δQ Cn U a b hLiveH1 x hx y
      (hNear.trans (by linarith)) hSeed hFail
  · have hFace:∀f:ActualOldRectInternalSortedFace432 p,
        chord (plaquetteGroup (actualFirstRawMIDConfig432 N cutN U) (actualOldFramePatchSite432
          (fineCenter step.L step.hL hNM y) p f.val.1) f.val.2.1 f.val.2.2)≤8*δ*(X idH).t:=by
      intro f
      let q:=actualOldRectInternalFaceRead432 (fineCenter step.L step.hL hNM y) p f
      let P:=compoundNativeParent N M step.L cutN
      have hq:nativeSupDist (nativeCenteredParent (m:=M.val) step.L q.1) (toNativeSite y)≤K0+2:=
        actualOldCoarseBoxParentRadius432 step.L p K0 step.hL hNM hSize y f.val.1
      have hTile:∀ab:Fin 2×Fin 2,
        chord ((X idH).fineGroup (actualFirstRawMIDTile432 N cutF cutN q ab))≤2*δ*(X idH).t:=by
        intro ab
        let ff:=actualFirstRawMIDTile432 N cutF cutN q ab
        let z:=P (siteEquiv (N*2) cutF ff.1)
        have hz:z=nativeCenteredParent (m:=M.val) step.L q.1:=by
          dsimp [z,P,ff]
          rw [compoundNativeParent,actualFirstRawMIDTileParent432,Equiv.symm_apply_apply]
        have hzy:dist (toNativeSite y) z≤r:=by
          rw [dist_comm,hz]
          exact (show dist (nativeCenteredParent (m:=M.val) step.L q.1) (toNativeSite y)≤(K0+2:ℕ) by exact_mod_cast hq).trans hR
        let l:Pr:=.inl ff
        have hi:z∈anchors l:=by
          obtain ⟨h0,h1,h2⟩:=hF ff
          simp [z,P,l,actualFirstOriginalPrAnchors432,firstFineIncident,h0,h1,h2]
        have hnot:ff∉Sf:=by
          intro hmem
          let seed:actualChosenSeeds Sf Sn Bad:=⟨.inl ff,by simp [actualChosenSeeds,hmem]⟩
          have hs:z∈Sites seed:=by
            simpa [l,seed,actualFirstOriginalPrAnchors432,firstGeneratedSeedSites,componentFineFace] using hi
          exact hSeed ⟨seed,z,hs,hzy⟩
        have hquery:l∈queries:=by
          unfold generatedProfileRows
          apply actualOldInnerNearbyMandatory432 Sites r A hr o hAo x z hx kind anchors l
          · exact hi
          · simp [l,actualFirstOriginalPrKind432,OriginalShortMandatoryKind851.radius]
            linarith [dist_triangle x (toNativeSite y) z,dist_comm z x]
        have hsn:smallProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup ff))≠0:=by
          intro hz0
          exact hLive l hquery (by simp [l,hProfile ff hnot,hz0])
        simpa [ff,mul_assoc] using actualSmallProfileUpper χ (δ*(X idH).t) _
          (mul_pos hδ ht) hχ hsn
      have hsum:=actualFirstRawMIDNativeTileChord432 N cutF cutN U q
      have htile:∀ab:Fin 2×Fin 2,chord (plaquetteGroup (sourceConfig (N*2) cutF U)
          (actualFirstRawMIDTile432 N cutF cutN q ab).1
          (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))≤2*δ*(X idH).t:=by
        intro ab
        obtain ⟨h0,h1,h2⟩:=hF (actualFirstRawMIDTile432 N cutF cutN q ab)
        simpa [Input.fineGroup,hRaw,h0,h1,h2,actualFirstRawMIDTile432] using hTile ab
      have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun ab _=>htile ab)
      have hcard:(∑ab:Fin 2×Fin 2,(2*δ*(X idH).t))=8*δ*(X idH).t:=by simp [Fintype.sum_prod_type,Fin.sum_univ_two];ring
      rw [hcard] at hh
      exact (by simpa [q,actualOldRectInternalFaceRead432,actualOldSortedFacePlaneAxis432] using hsum.trans hh)
    have hok:=actualFirstMIDRawSharedWeakSiteOK432 T axialDecode member decode δF δQ Cn
      p eP hLift hp hpn (actualFirstRawMIDConfig432 N cutN U) y
      (8*δ*(X idH).t) (by positivity) hsmall hFace
    exact fun hFail=>(hFail hok).elim

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstLocalLiveMIDFrameEligibility432
