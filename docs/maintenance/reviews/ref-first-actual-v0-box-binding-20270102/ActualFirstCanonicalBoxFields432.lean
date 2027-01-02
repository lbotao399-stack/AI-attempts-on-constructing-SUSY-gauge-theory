import ActualFirstCanonicalLiveBoxProvider432
import ActualFirstLocalPrimitiveSplitBox432
import Step05ActualFirstSignedLiveBoxOwn432
import Step05ActualFirstSignedIdentityBoxTransport432
import ActualFirstV0LiveDefaultH1432

/-! Concrete remaining Box slice constructor. The earlier exact
primitive record is split only at its Box fields; these are now
produced from the original actual selected canonical nonlinear
source and local H1/Pr, not accepted as free inequalities. Source
candidate, not a strict replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.NativeSchwartz XuGap.ActualNativeCurvatureChord851 XuGap.ActualAffectedCoarseBoxPrice851
  XuGap.ActualChosenSeedSector851
open XuGap.ActualFirstLocalPrimitiveOwner432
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
local notation "AK"=>RegisteredFirstComplement N M
local notation "Af"=>rawOwned (actualInnerMask Sites r A) AnchorF
local notation "Ab"=>rawOwned (actualInnerMask Sites r A) AnchorB
local notation "Ac"=>rawOwned (actualInnerMask Sites r A) AnchorC
local notation "Ak"=>rawOwned (actualInnerMask Sites r A) (actualFirstSignedComplementAnchor432 N M step.L cutN cutOut h)
local notation "Flag"=>actualFirstInnerFlagSites432 N M step.L cutF cutN X Sf Sn Bad r A
local notation "identBox"=>actualFirstRegisteredRawTiledBox432 N M cutF cutN step.L (K+2)
local notation "Bf"=>actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h identBox
local notation "Bn"=>actualFirstSignedIdentityNoiseBox432 M cutOut h actualOldCoarseBoundarySet432
local notation "k"=>actualOldFullBoxCoef432 step.L K Cn δQ
local notation "Lfr"=>k*(24*(step.L:ℝ)^4*(2*((K+2:ℕ):ℝ)+1)^4)
local notation "Lfc"=>3*k*(256*(1+((K+2:ℕ):ℝ))^4)
local notation "Lnr"=>(4:ℝ)
local notation "Lnc"=>(3*(256*(1+(1:ℝ))^4))

/-- The actual original MID physical field of the same raw source,
not an arbitrary anchor witness for row/column counting. -/
def firstCanonicalActualMIDBoxSource432:=
  actualFirstMIDRegisteredBoxInput432 N M cutN hc sc step v Up
    (actualNativeFieldToPaper (N*2) cutF Ubar) W
    (actualFirstRawTaggedNoise432 N M step.L step.J cutN T step.hL hNM
      decodeA member decodeB δF δQ Cn Up a b hδ1.le) R

/-- Only non-Box primitive numeric receipts and original local
live Pr/H1/current scheduled physical constants enter here.
All direct actual Box inequalities and owner closures are built. -/
def firstCanonicalActualBoxFields432(c μ:ℝ)
    (p0:BeforeActualBoxPrimitives (X h) Af Ab Ac Ak Flag c μ)
    (hLiveH1:∀l∈generatedLikelihoodRows Sites r o (actualFirstTagAnchors432 M),
      actualFirstRawTaggedLikelihood432 N M step.L step.J cutN T step.hL hNM
      decodeA member decodeB δF δQ Cn Up a b l≠0)
    (χ:ℝ→ℝ)(hδpos:0<p0.δf)(hδt:2*p0.δf≤1)(ht:0<(X idH).t)(hχ:∀q,4≤q→χ q=0)
    (profile:Pr→ℂ)(hLive:∀l∈queries,profile l≠0)
    (hProfileF:∀f:RF,f∉Sf→profile (.inl f)=
      (smallProfile χ (p0.δf*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (hProfileB:∀b:RB,b∉Sn→profile (.inr (.inl b))=
      (smallProfile χ (p0.W*(X idH).t) (chord ((X idH).noiseGroup b)):ℂ))
    (hM:2≤M.val)(hJ:0<step.J)(hLarge:p+2*step.L≤N.val)
    (hodd:2*((step.L-1)/2)=step.L-1)
    (hSmall:96*(p:ℝ)^10*(8*p0.δf*(X idH).t)<δF)
    (hPatch:((K+2:ℕ):ℝ)≤r)
    (hμ:0≤μ)(hDelayed:(X h).t*Lfr+(2*p0.W*(X h).t)*Lnr≤p0.δc/2)
    (hMedium:μ*(X h).t≤(X h).cdc*(X h).tc/4)
    (hFineMag:μ*(2*Lfc)≤(X h).bf/4)(hNoiseMag:μ*(Lnc/p0.W)≤(X h).κ/4):
    ActualBoxFields (X h) Af Ab Ac Ak Flag c μ p0:=by
  classical
  let Y:=firstCanonicalActualMIDBoxSource432 N M cutN cutF step hNM order δF δQ Cn hc sc v U Ubar W a b R hδ1
  have hk:0≤k:=by unfold actualOldFullBoxCoef432 actualOldFrameBoxConstant432; positivity
  have hu:=actualFirstRawTaggedRegisteredIdentityClosure432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM decodeA member decodeB δF δQ Cn hc sc step v U Ubar W a b hδ1.le R
  have hv:=actualFirstRawTaggedAllPhysicalIdentity432 N M step.L step.J cutN cutF cutOut T
    step.hL hNM decodeA member decodeB δF δQ Cn hc sc step v U Ubar W a b hδ1.le R
  have hs:=actualFirstRawTaggedAllChannelRegisteredShape432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM decodeA member decodeB δF δQ Cn hc sc step v Up
    (actualNativeFieldToPaper (N*2) cutF Ubar) (actualNativeFieldToPaper M cutOut W) a b hδ1.le R
  have hQ:∀e:RB,(X h).Q e=if h.2 e.2 then
      (X idH).Q (actualOldOrdinarySignedNativeStored432 cutOut h e)
      else ((X idH).Q (actualOldOrdinarySignedNativeStored432 cutOut h e))⁻¹:=by
    intro e
    rw [hv.2.2 h]
    simp [actualOldOrdinarySignedNativeField432,actualOldOrdinarySignedNativeStored432]
  have hK:((K+2:ℕ):ℝ)+4≤18*r:=by linarith
  have hOwn:=actualFirstSignedLiveBoxOwn432 N M step.L cutF cutN cutOut hNM X
    Sf Sn Bad r (by linarith) A o hAo h regular (K+2) hK
    profile hLive χ p0.δf p0.W hδpos hδt p0.hW ht hχ
    hs.1 hs.2.2 (hu.2.1 h) (hv.2.1 h) hQ (hu.2.2 h) hProfileF hProfileB
  refine ⟨Bf,Bn,k,Lfr,Lfc,Lnr,Lnc,hk,hμ,by positivity,by positivity,by norm_num,by norm_num,?_,?_,?_,?_,?_,?_,?_,hDelayed,hMedium,hFineMag,hNoiseMag⟩
  · intro q hq
    exact firstCanonicalOwnedLiveBox432 N M cutN cutF cutOut step hNM order δF δQ Cn
      hc sc v U Ubar W a b R hδ hδ1 hCn Sf Sn Bad r hr A o hAo h regular
      hLiveH1 χ p0.δf hδpos ht hχ profile hLive hProfileF hM hJ hLarge hodd hSmall hPatch q
      ((Finset.mem_filter.mp hq).2)
  · intro q
    rw [actualFirstSignedIdentityFineBoxRow432 N M cutF cutN cutOut h identBox k q]
    exact actualFirstRawTiledBoxRow432 N M cutF cutN step.L (K+2) step.hL hNM k hk _
  · intro f _ _
    rw [actualFirstSignedIdentityFineBoxColumn432 N M cutF cutN cutOut h identBox k f]
    exact actualFirstRawTiledBoxColumn432 N M cutF cutN Y (fun _=>rfl) (fun _=>⟨rfl,rfl,rfl⟩)
      step.L (K+2) k hk _
  · intro q
    rw [actualFirstSignedIdentityNoiseBoxRow432 M cutOut h actualOldCoarseBoundarySet432 q]
    exact actualOldRegisteredBoxNoiseRow432 _
  · intro b _ _
    rw [actualFirstSignedIdentityNoiseBoxColumn432 M cutOut h actualOldCoarseBoundarySet432 b]
    exact actualOldRegisteredBoxNoiseColumn432 Y (fun _=>rfl) (fun _=>⟨rfl,rfl,rfl⟩) _
  · intro q hq f hf hstrong
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOwn.1 q (Finset.mem_filter.mp hq).2 f hf hstrong⟩
  · intro q hq b hb hstrong
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOwn.2 q (Finset.mem_filter.mp hq).2 b hb hstrong⟩

end Step17Source.Occupied.HardTwo
