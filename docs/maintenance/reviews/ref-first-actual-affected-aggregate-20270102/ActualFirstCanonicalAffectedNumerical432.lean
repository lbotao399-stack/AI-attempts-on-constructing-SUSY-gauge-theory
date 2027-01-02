import ActualFirstAffectedLiveFinePath432
import ActualFirstCanonicalIndependentBox432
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
open XuGap.ActualAffectedLossFromRows851 XuGap.ActualAffectedNativeFineBound851
  XuGap.ActualOwnerMismatchDefectPrice851 XuGap.ActualOwnerLossPartition851
  XuGap.ActualVeryLargeSeedPrice851 XuGap.ActualCompleteFineReserve851
  XuGap.ActualNativeOwnerRawReserve851 XuGap.ActualFirstLocalPrimitiveOwner432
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


variable (hR:(R:ℝ)≤r/100000)(hPatch:((K+2:ℕ):ℝ)≤r)
variable (χ:ℝ→ℝ)(δ W0:ℝ)(hδpos:0<δ)(hδt:2*δ≤1)(hW:0<W0)
    (ht:0<(X idH).t)(hχ:∀u,4≤u→χ u=0)
variable (profile:Pr→ℂ)(hLive:∀l∈queries,profile l≠0)
    (hProfileF:∀f:RF,f∉Sf→profile (.inl f)=
      (smallProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (hProfileB:∀b:RB,b∉Sn→profile (.inr (.inl b))=
      (smallProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup b)):ℂ))
variable (Daff:ℕ)(Tbig:ℝ)
local notation "Aff"=>firstActualAffectedFaces432 N M cutN cutF cutOut step hNM order δF δQ Cn
      hc sc v U Ubar W a b R hδ1 Sf Sn Bad r A h Daff Tbig
variable (δc μ:ℝ)
variable (box0:IndependentActualBoxFields (X h) Af Ab Ac W0 δc μ)
variable (hb:box0.box=box)(hbd:box0.bd=bd)(hk0:box0.k=k)
variable (Ccarry BdefAbs BrowF BcolF BrowN BcolN Lrow Lcol Lcrow Lccol:ℝ)
local notation "CountCap"=>(6*(2*(Daff:ℝ)+1)^4)
local notation "Bf"=>6*BrowF*max (Real.sqrt (X h).cd) Lrow
local notation "Bn"=>12*W0*BrowN*Real.sqrt (X h).κ
local notation "Bbox"=>box0.Lfr+2*W0*box0.Lnr
local notation "Bc"=>6*max (Real.sqrt (X h).cdc) Lcrow*(box0.Lfr+2*W0*box0.Lnr)
local notation "Ff"=>3*BcolF*(Real.sqrt (X h).cd+Lcol)
local notation "Nn"=>3*BcolN*Real.sqrt (X h).κ
local notation "Fc"=>(Real.sqrt (X h).cdc+Lccol)*box0.Lfc
local notation "Nc"=>(Real.sqrt (X h).cdc+Lccol)*box0.Lnc

/-- Literal actual affected joint sum, computed from source rows,
not an assumed aggregate. The same independent Box is fixed
before this call. Actual analytic absolute caps remain numerical
suppliers (not hNumericalAffected itself). Source candidate. -/
theorem firstCanonicalAffectedNumericalFromActualRows432
    (hD:(Daff:ℝ)≤18*r)(htT:(X h).t≤Tbig)(hWT:2*W0*(X h).t≤Tbig)
    (htc:0≤(X h).tc)(htcFit:(X h).tc≤2*(X h).t)(htcSmall:(X h).tc≤1)
    (hcd:0≤(X h).cdc)(hbc:0≤(X h).bc)
    (hCcarry:0≤Ccarry)(hBdef:0≤BdefAbs)
    (hBrF:0≤BrowF)(hBcF:0≤BcolF)(hBrN:0≤BrowN)(hBcN:0≤BcolN)
    (hLr:0≤Lrow)(hLc:0≤Lcol)(hLcr:0≤Lcrow)(hLcc:0≤Lccol)
    (hCarry:∀q:CC C,|carry (X h).eval q|≤Ccarry*(X h).t)
    (hDef:∀q∈Aff,∀i:Fin 2,∀a:Fin 3,∑ p:CC C,|defectMatrix (X h).eval (q,i,a) p|≤BdefAbs)
    (hMfrow:∀q∈affectedSlots Aff,∑ p:FC RF,|(X h).M (.inl p) q|≤BrowF)
    (hMfcol:∀p:FC RF,∑ q:CC C,|(X h).M (.inl p) q|≤BcolF)
    (hMnrow:∀q∈affectedSlots Aff,∑ p:BC RB,|(X h).M (.inr p) q|≤BrowN)
    (hMncol:∀p:BC RB,∑ q:CC C,|(X h).M (.inr p) q|≤BcolN)
    (hellRow:∀p:RF,∀a:Fin 3,∑ z:RF×Fin 3,|(X h).ell (p,a) z|≤Lrow)
    (hellCol:∀z:RF×Fin 3,∑ p:RF×Fin 3,|(X h).ell p z|≤Lcol)
    (hellcRow:∀q:C,∀a:Fin 3,∑ z:C×Fin 3,|(X h).ellc (q,a) z|≤Lcrow)
    (hellcCol:∀z:C×Fin 3,∑ p:C×Fin 3,|(X h).ellc p z|≤Lccol)
    (hLiveH1:∀l∈generatedLikelihoodRows Sites r o (actualFirstTagAnchors432 M),
      actualFirstRawTaggedLikelihood432 N M step.L step.J cutN T step.hL hNM
      decodeA member decodeB δF δQ Cn Up a b l≠0)
    (hM:2≤M.val)(hJ:0<step.J)(hLarge:p+2*step.L≤N.val)
    (hodd:2*((step.L-1)/2)=step.L-1)
    (hSmall:96*(p:ℝ)^10*(8*δ*(X idH).t)<δF):
    let Cf:=Ccarry*(Ff+Fc)+2*(X h).bc*box0.Lfc
    let Cn0:=Ccarry*(Nn+Nc)+2*(X h).bc*box0.Lnc
    let Ca:=((X h).cdc+3*Ccarry^2*BdefAbs+Ccarry*(Bf+Bn+Bc)+2*(X h).bc*Bbox)*CountCap
    (∑ q∈Aff,(coarseLoss (X h) δc q+|mismatchEnergy (X h).eval q|+|defectEnergy (X h).eval q|))≤
      Cf*fineLinear (X h) Af+Cn0*(X h).t*(∑ b∈veryNoise (X h) Ab (2*W0*(X h).t),chord ((X h).noiseGroup b))+
      Ca*(X h).t^2*((veryFine (X h) Af Tbig).card:ℝ)+Ca*(X h).t^2*((veryNoise (X h) Ab Tbig).card:ℝ) := by
  classical
  dsimp only
  have hAff:Aff⊆Ac:=Finset.filter_subset _ _
  have hAc:∀q∈affectedSlots Aff,q.1∈Ac:=by
    intro q hq
    exact hAff (Finset.mem_product.mp hq).1
  have count0:=firstActualAffectedFacesCount432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular χ δ W0 hδpos hδt hW ht hχ
    profile hLive hProfileF hProfileB Daff Tbig hD htT hWT
  have countReal:(Aff.card:ℝ)≤CountCap*((veryFine (X h) Af Tbig).card+(veryNoise (X h) Ab Tbig).card:ℕ):=by
    exact_mod_cast count0
  have hPathF':∀q∈affectedSlots Aff,∀z:RF×Fin 3,z.1∉Af→(X h).t<chord ((X h).fineGroup z.1)→
      ∀i:FC RF,(X h).M (.inl i) q=0∨fineCoef (X h) z i=0:=by
    intro q hq z hz hs i
    exact firstActualAffectedMfPath432 N M cutN cutF cutOut step hNM order δF δQ Cn
      hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular hR
      χ δ W0 hδpos hδt hW ht hχ profile hLive hProfileF q (hAc q hq) z hz hs i
  have hPathN':∀q∈affectedSlots Aff,∀b:BC RB,b.1∉Ab→2*W0*(X h).t<chord ((X h).noiseGroup b.1)→
      (X h).M (.inr b) q=0:=by
    intro q hq b0 hb hs
    exact firstActualAffectedMnPath432 N M cutN cutF cutOut step hNM order δF δQ Cn
      hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular hR
      χ W0 hW ht hχ profile hLive hProfileB q (hAc q hq) b0 hb hs
  have hBox':∀q∈affectedSlots Aff,∀z:C×Fin 3,coarseCoef (X h) z q≠0→
      chord ((X h).coarseGroup z.1)≤fineBoxValue (X h) box0.box box0.k z+noiseBoxValue (X h) box0.bd z:=by
    intro q hq z hz
    rw [hb,hbd,hk0]
    exact firstActualAffectedCoarseNearbyBox432 N M cutN cutF cutOut step hNM order δF δQ Cn
      hc sc v U Ubar W a b R hδ hδ1 hCn Sf Sn Bad r hr A o hAo h regular hR hPatch
      χ δ hδpos ht hχ profile hLive hProfileF q (hAc q hq) z hz hLiveH1 hM hJ hLarge hodd hSmall
  have hPathCF':∀q∈affectedSlots Aff,∀f:RF,f∉Af→(X h).t<chord ((X h).fineGroup f)→
      ∀z:C×Fin 3,coarseCoef (X h) z q=0∨fineBoxCoef box0.box box0.k f z=0:=by
    intro q hq f hf hs z
    rw [hb,hk0]
    exact firstActualAffectedCoarseFinePath432 N M cutN cutF cutOut step hNM order δF δQ Cn
      hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular hR hPatch
      χ δ W0 hδpos hδt hW ht hχ profile hLive hProfileF q (hAc q hq) z f hf hs
  have hPathCN':∀q∈affectedSlots Aff,∀b:RB,b∉Ab→2*W0*(X h).t<chord ((X h).noiseGroup b)→
      ∀z:C×Fin 3,coarseCoef (X h) z q=0∨noiseBoxCoef box0.bd b z=0:=by
    intro q hq b0 hb0 hs z
    rw [hbd]
    exact firstActualAffectedCoarseNoisePath432 N M cutN cutF cutOut step hNM order δF δQ Cn
      hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular hR
      χ W0 hW ht hχ profile hLive hProfileB q (hAc q hq) z b0 hb0 hs
  have htx:0≤(X h).t:=by exact ht.le
  have ans:=actualAffectedJointFromRows432 (X h) Af Ab Aff box0.box box0.bd
    box0.k δc W0 Tbig Ccarry BdefAbs BrowF BcolF BrowN BcolN Lrow Lcol Lcrow Lccol
    box0.Lfr box0.Lfc box0.Lnr box0.Lnc CountCap htx htc htcFit htcSmall hcd hbc
    hW box0.hk hCcarry hBdef hBrF hBcF hBrN hBcN hLr hLc hLcr hLcc
    box0.hLfr box0.hLfc box0.hLnr box0.hLnc (by positivity)
    hCarry hDef hMfrow hMfcol hMnrow hMncol hellRow hellCol hellcRow hellcCol
    hPathF' hPathN' hBox' (fun q hq c=>box0.hBox (q,c) (hAff hq))
    box0.hFr box0.hFc box0.hNr box0.hNc hPathCF' hPathCN'
    (fun q hq=>box0.hOwnF q (hAff hq)) (fun q hq=>box0.hOwnB q (hAff hq)) countReal
  dsimp only at ans
  convert ans using 1 <;> push_cast <;> ring

end Step17Source.Occupied.HardTwo
