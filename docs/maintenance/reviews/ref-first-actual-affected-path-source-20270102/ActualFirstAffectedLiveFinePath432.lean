import ActualFirstCanonicalLiveBoxProvider432
import Step05ActualFirstRegisteredCoarseCoefOwnerRadius432
import Step05ActualFirstRegisteredCarryOwnerRadius432
import Step05ActualFirstRegisteredRawEllOwnerClosure432
import Step05ActualFirstSignedPhysicalBoxLiveOwner432
import Step05ActualFirstSignedTransportedBoxOwnerRadius432
import OriginalActualAffectedNativeFineSource851
import ActualOldNativeAffectedJointFromActualRows432
import ActualOldSignedAffectedWitnessCount432

/-! Actual affected path closure from the same original local
V0-live Pr/H1, using exact physical support and nearby Box source.
No assumption that a nearby coarse ellc argument is itself owned.
Source candidate only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.NativeSchwartz XuGap.ActualNativeCurvatureChord851 XuGap.ActualAffectedCoarseBoxPrice851
  XuGap.ActualChosenSeedSector851
open XuGap.ActualAffectedNativeFineSource851 XuGap.ActualAffectedNativeCoarseSource851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix
variable (N M:ℕ+)(cutN:Paper.Lattice N)(cutF:Paper.Lattice(N*2))(cutOut:Paper.Lattice M)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (order:Site M.val→FrameOrder)
local notation "Rect"=>RawTopNativeStationaryRect432 step
local notation "D"=>ActualFirstVariableOffsetChoice step.L step.J
local notation "T"=>rawTopNativeStationaryTable432 step hNM order
local notation "decodeA"=>(fun (_:Site M.val)(x:Rect×FrameOrder)=>x)
local notation "member"=>(fun (_:Link M.val)(d:D)=>T.member d)
local notation "decodeB"=>(fun (_:Link M.val)(d:D)=>d)
local notation "P"=>rawTopNativeStationaryRadius432 step
local notation "p"=>2*P+1
local notation "K"=>2*step.J+8

variable (δF δQ Cn:ℝ)
variable (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(v:ActualPhysicalRowScalars)
  (U Ubar:Config(N*2).val)(W:Config M.val)
  (a:Site M.val→Rect×FrameOrder)(b:Link M.val→D)(R:ℕ)(hδ:0<δQ)(hδ1:δQ<1)(hCn:0≤Cn)
local notation "Up"=>actualNativeFieldToPaper (N*2) cutF U
local notation "X"=>actualFirstRawTaggedAllChannelInput432 N M step.L step.J cutN cutF cutOut
  T step.hL hNM decodeA member decodeB δF δQ Cn hc sc step v
  Up (actualNativeFieldToPaper (N*2) cutF Ubar) (actualNativeFieldToPaper M cutOut W) a b hδ1.le R
local notation "RF"=>RegisteredFace(N*2).val
local notation "RB"=>RegisteredBond M.val
local notation "C"=>RegisteredFace M.val
local notation "idH"=>actualFirstIdentityChannel432
variable (Sf:Finset RF)(Sn:Finset RB)(Bad:Finset(NativeSite M.val))
local notation "Sites"=>firstGeneratedSeedSites N M step.L cutF cutN X idH id Sf Sn Bad
variable (r:ℝ)(hr:1≤r)(A:ActualInnerComponent Sites r)
  (o:originalFullSeedComponent851 Sites r)(hAo:A∈actualInnerOwnersOfFull Sites r o)
  (h:ActualFirstSignedChannel432)
local notation "AnchorC"=>fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1
variable (regular:Finset (Link(N*2).val))
local notation "Pr"=>ActualFirstOriginalPhysicalPr432 N RF RB regular
local notation "kind"=>actualFirstOriginalPrKind432 N regular
local notation "anchors"=>actualFirstOriginalPrAnchors432 N M step.L (X idH) cutF cutN regular
local notation "queries"=>generatedProfileRows Sites r o kind anchors

local notation "AnchorF"=>actualFirstRawSignedPhysicalOrientedAnchor432 N M step.L cutN cutF (cutN+1) h
local notation "AnchorB"=>fun b:RB=>actualOldSignedCoarseAnchor432 cutOut h b.1
local notation "Af"=>rawOwned (actualInnerMask Sites r A) AnchorF
local notation "Ab"=>rawOwned (actualInnerMask Sites r A) AnchorB
local notation "Ac"=>rawOwned (actualInnerMask Sites r A) AnchorC
-- Exact signed copied bank which actually formed the M coefficients.
local notation "UcopyH"=>sourceConfig (N*2) cutF
  (actualFirstSignedFinePullFieldAt432 N h (cutN+1) (actualNativeFieldToPaper (N*2) cutF Ubar))
local notation "box"=>actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h
  (actualFirstRegisteredRawTiledBox432 N M cutF cutN step.L (K+2))
local notation "bd"=>actualFirstSignedIdentityNoiseBox432 M cutOut h actualOldCoarseBoundarySet432
local notation "k"=>actualOldFullBoxCoef432 step.L K Cn δQ

theorem firstActualSignedRegisteredPathInput432:
    X h=registeredFirstInput N M hc sc step v cutF cutN (X h).U UcopyH (X h).V (X h).Q R:=rfl

variable (hR:(R:ℝ)≤r/100000)(hPatch:((K+2:ℕ):ℝ)≤r)
variable (χ:ℝ→ℝ)(δ W0:ℝ)(hδpos:0<δ)(hδt:2*δ≤1)(hW:0<W0)
    (ht:0<(X idH).t)(hχ:∀u,4≤u→χ u=0)
variable (profile:Pr→ℂ)(hLive:∀l∈queries,profile l≠0)
    (hProfileF:∀f:RF,f∉Sf→profile (.inl f)=
      (smallProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (hProfileB:∀b:RB,b∉Sn→profile (.inr (.inl b))=
      (smallProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup b)):ℂ))

/-- Physical strong fine source closure for ANY true nearby read,
not only a member of the current Box. Local live Pr proves its
actual seed ownership using signed stored face inverse. -/
theorem firstActualLiveAffectedStrongFine432(q:C)(hq:q∈Ac)(f:RF)
    (hd:dist (AnchorC q) (AnchorF f)≤18*r)
    (hstrong:(X h).t<chord ((X h).fineGroup f)):f∈Af:=by
  have hu:=actualFirstRawTaggedRegisteredIdentityClosure432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM decodeA member decodeB δF δQ Cn hc sc step v U Ubar W a b hδ1.le R
  have hs:=actualFirstRawTaggedAllChannelRegisteredShape432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM decodeA member decodeB δF δQ Cn hc sc step v Up
    (actualNativeFieldToPaper (N*2) cutF Ubar) (actualNativeFieldToPaper M cutOut W) a b hδ1.le R
  have hs0:(X idH).t<chord ((X idH).fineGroup (actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h f)):=by
    simpa [hu.2.2 h,actualFirstRegisteredRawSignedChord432 N M step.L cutN cutF X (cutN+1) h hs.1 (hu.2.1 h)] using hstrong
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualFirstSignedStrongFineBoxLiveOwner432
    N M step.L cutF cutN X Sf Sn Bad r (by linarith) A o hAo h regular profile hLive
    χ δ W0 hδpos hδt hW ht hχ (hs.1 idH) hProfileF (AnchorC q) (Finset.mem_filter.mp hq).2 f hd hs0⟩

/-- Actual native retained Mf→fineCoef argument: direct sine
branch identical site, ell branch uses its true cutoff route.
A strong source outside Af cannot have nonzero product. -/
theorem firstActualAffectedMfPath432(q:CC C)(hq:q.1∈Ac)(z:RF×Fin 3)(hout:z.1∉Af)
    (hstrong:(X h).t<chord ((X h).fineGroup z.1))(i:FC RF):
    (X h).M (.inl i) q=0∨fineCoef (X h) z i=0:=by
  classical
  by_cases hm:(X h).M (.inl i) q=0
  · exact Or.inl hm
  right
  by_contra hf
  have hReg:=firstActualSignedRegisteredPathInput432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 h
  have hm':(registeredFirstInput N M hc sc step v cutF cutN (X h).U UcopyH (X h).V (X h).Q R).M (.inl i) q≠0:=by
    simpa only [←hReg] using hm
  have hmrad:=actualFirstRegisteredMfOwnerRadius432 N M cutF cutN cutOut h hc sc step hNM v
    (X h).U UcopyH (X h).V (X h).Q R i q hm'
  have hellrad:dist (AnchorF i.1) (AnchorF z.1)≤r/50:=by
    by_cases h0:i.2.1=0
    · have he:z=(i.1,i.2.2):=by by_contra hh; exact hf (by simp [fineCoef,h0,hh])
      rw [he];simp;linarith
    · have he:(X h).ell (i.1,i.2.2) z≠0:=by simpa [fineCoef,h0] using hf
      rw [hReg] at he
      exact actualFirstRegisteredRawEllOwnerRadius432 N M step.L cutF cutN hNM h hc sc step v
        (X h).U UcopyH (X h).V (X h).Q R r hR (by linarith) i.1 z.1 i.2.2 z.2 he
  have hd:dist (AnchorC q.1) (AnchorF z.1)≤18*r:=by
    linarith [dist_triangle (AnchorC q.1) (AnchorF i.1) (AnchorF z.1),dist_comm (AnchorF i.1) (AnchorC q.1)]
  exact hout (firstActualLiveAffectedStrongFine432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular χ δ W0 hδpos hδt hW ht hχ
    profile hLive hProfileF q.1 hq z.1 hd hstrong)

theorem firstActualLiveAffectedStrongNoise432(q:C)(hq:q∈Ac)(b0:RB)
    (hd:dist (AnchorC q) (AnchorB b0)≤18*r)
    (hstrong:2*W0*(X h).t<chord ((X h).noiseGroup b0)):b0∈Ab:=by
  have hu:=actualFirstRawTaggedRegisteredIdentityClosure432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM decodeA member decodeB δF δQ Cn hc sc step v U Ubar W a b hδ1.le R
  have hv:=actualFirstRawTaggedAllPhysicalIdentity432 N M step.L step.J cutN cutF cutOut T
    step.hL hNM decodeA member decodeB δF δQ Cn hc sc step v U Ubar W a b hδ1.le R
  have hs:=actualFirstRawTaggedAllChannelRegisteredShape432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM decodeA member decodeB δF δQ Cn hc sc step v Up
    (actualNativeFieldToPaper (N*2) cutF Ubar) (actualNativeFieldToPaper M cutOut W) a b hδ1.le R
  have hQ:(X h).Q b0=if h.2 b0.2 then (X idH).Q (actualOldOrdinarySignedNativeStored432 cutOut h b0)
      else ((X idH).Q (actualOldOrdinarySignedNativeStored432 cutOut h b0))⁻¹:=by
    rw [hv.2.2 h]
    simp [actualOldOrdinarySignedNativeField432,actualOldOrdinarySignedNativeStored432]
  have hs0:2*W0*(X idH).t<chord ((X idH).noiseGroup (actualFirstSignedNoiseNativeEquiv432 M cutOut h b0)):=by
    simpa [hu.2.2 h,actualFirstSignedNoiseChord432 N M step.L cutF cutN cutOut X h b0 hs.2.2 (hv.2.1 h) hQ] using hstrong
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualFirstSignedStrongNoiseBoxLiveOwner432
    N M step.L cutF cutN cutOut X Sf Sn Bad r (by linarith) A o hAo h regular profile hLive
    χ W0 hW ht hχ (hs.2.2 idH) hProfileB (AnchorC q) (Finset.mem_filter.mp hq).2 b0 hd hs0⟩

theorem firstActualAffectedMnPath432(q:CC C)(hq:q.1∈Ac)(b0:BC RB)(hout:b0.1∉Ab)
    (hstrong:2*W0*(X h).t<chord ((X h).noiseGroup b0.1)):(X h).M (.inr b0) q=0:=by
  by_contra hm
  have hReg:=firstActualSignedRegisteredPathInput432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 h
  have hm':(registeredFirstInput N M hc sc step v cutF cutN (X h).U UcopyH (X h).V (X h).Q R).M (.inr b0) q≠0:=by
    simpa only [←hReg] using hm
  have hd:=actualFirstRegisteredMnOwnerRadius432 N M cutF cutN cutOut h hc sc step hNM v
    (X h).U UcopyH (X h).V (X h).Q R b0 q hm'
  have hR':((R/(2*step.L):ℕ):ℝ)≤r/100000:=
    (by exact_mod_cast Nat.div_le_self R (2*step.L)).trans hR
  have hd':dist (AnchorC q.1) (AnchorB b0.1)≤18*r:=by rw [dist_comm];linarith
  exact hout (firstActualLiveAffectedStrongNoise432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular χ W0 hW ht hχ
    profile hLive hProfileB q.1 hq b0.1 hd' hstrong)

/-- Same actual nearby coarse source used by coarseCoef. Both
literal direct and ellc branches have the physical Rout bound. -/
theorem firstActualAffectedCoarseCoefRadius432(z:C×Fin 3)(q:CC C)
    (hne:coarseCoef (X h) z q≠0):dist (AnchorC z.1) (AnchorC q.1)≤((R/(2*step.L):ℕ):ℝ):=by
  have hReg:=firstActualSignedRegisteredPathInput432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 h
  rw [hReg] at hne
  exact actualFirstRegisteredCoarseCoefOwnerRadius432 N M cutF cutN cutOut h hc sc step v
    (X h).U UcopyH (X h).V (X h).Q R z q hne

/-- Source q' may be outside Ac. Its actual Box strong input
is still owned by the original live inner A through the true
owned q and combined physical distance. -/
theorem firstActualAffectedCoarseFinePath432(q:CC C)(hq:q.1∈Ac)(z:C×Fin 3)(f:RF)
    (hout:f∉Af)(hstrong:(X h).t<chord ((X h).fineGroup f)):
    coarseCoef (X h) z q=0∨fineBoxCoef box k f z=0:=by
  classical
  by_cases hc0:coarseCoef (X h) z q=0
  · exact Or.inl hc0
  right
  by_contra hf
  have hmem:f∈box z.1:=by by_contra hn; exact hf (by simp [fineBoxCoef,hn])
  have hqz:=firstActualAffectedCoarseCoefRadius432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 h z q hc0
  have hfz:=actualFirstSignedTransportedRawBoxOwnerRadius432 N M step.L cutF cutN cutOut hNM h
    (K+2) z.1 f hmem
  have hR':((R/(2*step.L):ℕ):ℝ)≤r/100000:=
    (by exact_mod_cast Nat.div_le_self R (2*step.L)).trans hR
  have hd:dist (AnchorC q.1) (AnchorF f)≤18*r:=by
    linarith [dist_triangle (AnchorC q.1) (AnchorC z.1) (AnchorF f),dist_comm (AnchorC z.1) (AnchorC q.1),dist_comm (AnchorF f) (AnchorC z.1)]
  exact hout (firstActualLiveAffectedStrongFine432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular χ δ W0 hδpos hδt hW ht hχ
    profile hLive hProfileF q.1 hq f hd hstrong)

theorem firstActualAffectedCoarseNoisePath432(q:CC C)(hq:q.1∈Ac)(z:C×Fin 3)(b0:RB)
    (hout:b0∉Ab)(hstrong:2*W0*(X h).t<chord ((X h).noiseGroup b0)):
    coarseCoef (X h) z q=0∨noiseBoxCoef bd b0 z=0:=by
  classical
  by_cases hc0:coarseCoef (X h) z q=0
  · exact Or.inl hc0
  right
  by_contra hb
  have hmem:b0∈bd z.1:=by by_contra hn; exact hb (by simp [noiseBoxCoef,hn])
  have hqz:=firstActualAffectedCoarseCoefRadius432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 h z q hc0
  have hbz:=actualFirstSignedTransportedNoiseBoxOwnerRadius432 M cutOut h z.1 b0 hmem
  have hR':((R/(2*step.L):ℕ):ℝ)≤r/100000:=
    (by exact_mod_cast Nat.div_le_self R (2*step.L)).trans hR
  have hd:dist (AnchorC q.1) (AnchorB b0)≤18*r:=by
    linarith [dist_triangle (AnchorC q.1) (AnchorC z.1) (AnchorB b0),dist_comm (AnchorC z.1) (AnchorC q.1),dist_comm (AnchorB b0) (AnchorC z.1)]
  exact hout (firstActualLiveAffectedStrongNoise432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular χ W0 hW ht hχ
    profile hLive hProfileB q.1 hq b0 hd hstrong)

/-- Call the original actual LIVE nearby nonlinear Box from the
owned q, NOT its possibly unowned neighboring coarse source z. -/
theorem firstActualAffectedCoarseNearbyBox432(q:CC C)(hq:q.1∈Ac)(z:C×Fin 3)
    (hne:coarseCoef (X h) z q≠0)
    (hLiveH1:∀l∈generatedLikelihoodRows Sites r o (actualFirstTagAnchors432 M),
      actualFirstRawTaggedLikelihood432 N M step.L step.J cutN T step.hL hNM
      decodeA member decodeB δF δQ Cn Up a b l≠0)
    (hM:2≤M.val)(hJ:0<step.J)(hLarge:p+2*step.L≤N.val)
    (hodd:2*((step.L-1)/2)=step.L-1)
    (hSmall:96*(p:ℝ)^10*(8*δ*(X idH).t)<δF):
    chord ((X h).coarseGroup z.1)≤fineBoxValue (X h) box k z+noiseBoxValue (X h) bd z:=by
  have hqz:=firstActualAffectedCoarseCoefRadius432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 h z q hne
  have hR':((R/(2*step.L):ℕ):ℝ)≤r/100000:=
    (by exact_mod_cast Nat.div_le_self R (2*step.L)).trans hR
  exact actualFirstSignedRawTaggedLiveBoxFromProfiles432 N M cutN cutF cutOut T
    decodeA member decodeB δF δQ Cn hc sc v U Ubar W a b R hδ hδ1 hCn
    Sf Sn Bad r hr A o hAo h regular hLiveH1 χ δ hδpos ht hχ profile hLive hProfileF
    hM p K (by positivity) hJ hLarge (firstCanonicalLiveBoxWidth432 step) hodd (firstCanonicalLiveBoxSampleCap432 step)
    (firstCanonicalLiveBoxPatchEquiv432 step) (firstCanonicalLiveBoxPatchLift432 N M step hNM order)
    (firstCanonicalLiveBoxMember432 N M step hNM order) hSmall hPatch
    (AnchorC q.1) (Finset.mem_filter.mp hq).2 z ((R/(2*step.L):ℕ):ℝ)
    (by simpa [dist_comm] using hqz) (by linarith)

/-- Literal affected set on actual signed raw odd-root source
and coarse noise; no ordinary N fine-parent substitution. -/
def firstActualAffectedFaces432(D:ℕ)(Tbig:ℝ):Finset C:=by
  classical
  exact Ac.filter fun q=>
    (∃f:RF,Tbig<chord ((X h).fineGroup f)∧nativeSupDist (AnchorC q) (AnchorF f)≤D)∨
    (∃b:RB,Tbig<chord ((X h).noiseGroup b)∧nativeSupDist (AnchorC q) (AnchorB b)≤D)

/-- Actual affected count with true raw odd-root anchor, not the
ordinary old fine-parent function. -/
theorem firstActualAffectedFacesCount432(D:ℕ)(Tbig:ℝ)(hD:(D:ℝ)≤18*r)
    (htT:(X h).t≤Tbig)(hWT:2*W0*(X h).t≤Tbig):
    (firstActualAffectedFaces432 N M cutN cutF cutOut step hNM order δF δQ Cn
      hc sc v U Ubar W a b R hδ1 Sf Sn Bad r A h D Tbig).card≤
    (6*(2*D+1)^4)*((veryFine (X h) Af Tbig).card+(veryNoise (X h) Ab Tbig).card):=by
  classical
  let Aff:=firstActualAffectedFaces432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 Sf Sn Bad r A h D Tbig
  let fb:=fun f:RF=>actualOldSignedAffectedBall432 cutOut h D (AnchorF f)
  let nb:=fun b0:RB=>actualOldSignedAffectedBall432 cutOut h D (AnchorB b0)
  let Flarge:=veryFine (X h) Af Tbig
  let Blarge:=veryNoise (X h) Ab Tbig
  have hsub:Aff⊆Flarge.biUnion fb∪Blarge.biUnion nb:=by
    intro q hq
    obtain ⟨hq,hs⟩:=Finset.mem_filter.mp hq
    rcases hs with ⟨f,hf,hd⟩|⟨b0,hb,hd⟩
    · have hd0:dist (AnchorC q) (AnchorF f)≤18*r:=
        (by exact_mod_cast hd).trans hD
      have hown:=firstActualLiveAffectedStrongFine432 N M cutN cutF cutOut step hNM order δF δQ Cn
        hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular χ δ W0 hδpos hδt hW ht hχ
        profile hLive hProfileF q hq f hd0 (htT.trans_lt hf)
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨f,Finset.mem_filter.mpr ⟨hown,hf⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩)
    · have hd0:dist (AnchorC q) (AnchorB b0)≤18*r:=
        (by exact_mod_cast hd).trans hD
      have hown:=firstActualLiveAffectedStrongNoise432 N M cutN cutF cutOut step hNM order δF δQ Cn
        hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular χ W0 hW ht hχ
        profile hLive hProfileB q hq b0 hd0 (hWT.trans_lt hb)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b0,Finset.mem_filter.mpr ⟨hown,hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩)
  have hf:(Flarge.biUnion fb).card≤(6*(2*D+1)^4)*Flarge.card:=by
    apply Finset.card_biUnion_le.trans
    simpa [Finset.sum_const,mul_comm] using Finset.sum_le_sum
      (s:=Flarge) (fun f _=>actualOldSignedAffectedBallCard432 cutOut h D (AnchorF f))
  have hb:(Blarge.biUnion nb).card≤(6*(2*D+1)^4)*Blarge.card:=by
    apply Finset.card_biUnion_le.trans
    simpa [Finset.sum_const,mul_comm] using Finset.sum_le_sum
      (s:=Blarge) (fun b0 _=>actualOldSignedAffectedBallCard432 cutOut h D (AnchorB b0))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le.trans (by omega))

end Step17Source.Occupied.HardTwo
