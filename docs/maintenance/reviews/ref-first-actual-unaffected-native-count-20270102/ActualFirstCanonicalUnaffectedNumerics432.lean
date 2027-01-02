import ActualFirstAffectedLiveFinePath432
import ActualFirstCanonicalIndependentBox432
import ActualFirstUnaffectedPrimitiveDelay432
import Step05ActualFirstSignedInnerCoarseCount432
import Step05ActualFirstInnerLivePrCountExact432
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
open XuGap.ActualFirstLocalPrimitiveOwner432 XuGap.ActualFirstUnaffectedPrimitiveDelay432
  XuGap.ActualNativeReserveFromCarry851 XuGap.ActualPhysicalCarryPrice851
  XuGap.ActualLocalOwnerRawSeed851 XuGap.ActualVeryLargeSeedPrice851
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


local notation "Flag"=>actualFirstInnerFlagSites432 N M step.L cutF cutN X Sf Sn Bad r A
local notation "Ak"=>rawOwned (actualInnerMask Sites r A) (actualFirstSignedComplementAnchor432 N M step.L cutN cutOut h)
variable (Daff:ℕ)(Tbig W0 δc μ:ℝ)
local notation "Aff"=>firstActualAffectedFaces432 N M cutN cutF cutOut step hNM order δF δQ Cn
      hc sc v U Ubar W a b R hδ1 Sf Sn Bad r A h Daff Tbig
variable (box0:IndependentActualBoxFields (X h) Af Ab Ac W0 δc μ)
variable (hb:box0.box=box)(hbd:box0.bd=bd)
theorem firstCanonicalActualUnaffectedNoLarge432
    (hT:0≤Tbig)(hTt:(X h).t≤Tbig)(hTnoise:2*W0*(X h).t≤Tbig)
    (hSmall:Tbig*(box0.Lfr+box0.Lnr)≤δc)
    (hD:(K+2)+4≤Daff)(hDnoise:4≤Daff):
    ∀q∈Ac\Aff,chord ((X h).coarseGroup q)≤δc:=by
  classical
  have hBox:∀q∈Ac,∀z:C×Fin 3,z.1=q→chord ((X h).coarseGroup z.1)≤
      fineBoxValue (X h) box box0.k z+noiseBoxValue (X h) bd z:=by
    intro q hq z hz
    rw [←hb,←hbd]
    exact box0.hBox z (by simpa [hz] using hq)
  have hFr:∀z:C×Fin 3,∑ p:RF,|fineBoxCoef box box0.k p z|≤box0.Lfr:=by rw [←hb];exact box0.hFr
  have hNr:∀z:C×Fin 3,∑ b:RB,|noiseBoxCoef bd b z|≤box0.Lnr:=by rw [←hbd];exact box0.hNr
  have hOF:∀q∈Ac,∀p∈box q,Tbig<chord ((X h).fineGroup p)→p∈Af:=by
    intro q hq p hp hs
    exact box0.hOwnF q hq p (by simpa [hb] using hp) (hTt.trans_lt hs)
  have hOB:∀q∈Ac,∀b∈bd q,Tbig<chord ((X h).noiseGroup b)→b∈Ab:=by
    intro q hq b hb0 hs
    exact box0.hOwnB q hq b (by simpa [hbd] using hb0) (hTnoise.trans_lt hs)
  intro q hq
  obtain ⟨hqA,hqN⟩:=Finset.mem_sdiff.mp hq
  by_contra! badQ
  rcases actualFirstSignedThirdFlagWitness432 N M step.L cutF cutN cutOut X Sf Sn Bad r A h
    (K+2) Tbig δc box0.k box0.Lfr box0.Lnr hT box0.hk hSmall hBox hFr hNr hOF hOB q hqA badQ with
    ⟨p,hp,hbox⟩|⟨b0,hb0,hbd0⟩
  · have hd:=actualFirstSignedTransportedRawBoxOwnerRadius432 N M step.L cutF cutN cutOut hNM h
      (K+2) q p hbox
    have hd':nativeSupDist (AnchorC q) (AnchorF p)≤Daff:=by
      change (nativeSupDist (AnchorF p) (AnchorC q):ℝ)≤_ at hd
      rw [nativeSupSymm] at hd
      exact_mod_cast hd.trans (by exact_mod_cast hD)
    exact hqN (Finset.mem_filter.mpr ⟨hqA,Or.inl ⟨p,(Finset.mem_filter.mp hp).2,hd'⟩⟩)
  · have hd:=actualFirstSignedTransportedNoiseBoxOwnerRadius432 M cutOut h q b0 hbd0
    have hd':nativeSupDist (AnchorC q) (AnchorB b0)≤Daff:=by
      change (nativeSupDist (AnchorB b0) (AnchorC q):ℝ)≤_ at hd
      rw [nativeSupSymm] at hd
      exact_mod_cast hd.trans (by exact_mod_cast hDnoise)
    exact hqN (Finset.mem_filter.mpr ⟨hqA,Or.inr ⟨b0,(Finset.mem_filter.mp hb0).2,hd'⟩⟩)

/-- Exact coarse carry from real original clip, not a supplied
coarse carry amplitude witness. -/
theorem firstCanonicalActualCarry432(Lcap:ℝ)(hL:0≤Lcap)(hTc:0≤(X h).tc)
    (hfit:(X h).tc≤2*(X h).t)
    (hell:∀p:C,∀a:Fin 3,∑ q:C×Fin 3,|(X h).ellc (p,a) q|*
      Real.exp ((X h).dc p q.1/(X h).rsel)≤Lcap):
    ∀q:CC C,|carry (X h).eval q|≤2*carryCap (X h) Lcap*(X h).t:=by
  intro q
  have h0:=evalCarryAbs (X h) hTc Lcap hL hell q
  have hC:=carryCapNonneg (X h) Lcap
  unfold carryCap at *
  exact h0.trans (by nlinarith only [mul_le_mul_of_nonneg_left hfit hC])

/-- Actual first LIVE chosen count and original coarse count derive
the delay on the same X, with scalar arithmetic only remaining.
No aggregate hDelayedUnaffected taken as a premise. -/
theorem firstCanonicalActualUnaffectedDelay432
    (χ:ℝ→ℝ)(δ:ℝ)(hδpos:0<δ)(hδt:2*δ≤1)(hW:0<W0)
    (ht:0<(X idH).t)(hχ:∀u,4≤u→χ u=0)
    (hplateau:∀z,0≤z→z≤1→χ z=1)
    (profile:Pr→ℂ)(hLive:∀l∈queries,profile l≠0)
    (hProfileF:∀f:RF,f∈Sf→profile (.inl f)=
      (largeProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (hProfileB:∀b:RB,b∈Sn→profile (.inr (.inl b))=
      (largeProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup b)):ℂ))
    (Rinner:ℕ)(hRinner:2*r≤(Rinner:ℝ))
    (Lcap E Bdef c:ℝ)(hcdc:0≤(X h).cdc)(hE:0≤E)(hDef:0≤Bdef)
    (hDelay:24*(2*(Rinner:ℝ)+1)^4*
      ((X h).cdc*(X h).tc^4/8+6*(2*carryCap (X h) Lcap*(X h).t)*E+
        3*(2*carryCap (X h) Lcap*(X h).t)^2*Bdef)≤c/4*(X h).t^2):
    let V:=2*carryCap (X h) Lcap*(X h).t
    ((X h).cdc*(X h).tc^4/8+6*V*E+3*V^2*Bdef)*((Ac\Aff).card:ℝ)≤
      c/4*(X h).t^2*(actualN (X h) Af Ab Flag δ W0:ℝ) := by
  classical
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
  have count0:=actualFirstSignedInnerCoarseCount432 N M step.L cutF cutN cutOut X Sf Sn Bad r A h
    Rinner hRinner
  have count1:=actualFirstInnerLivePrCountExact432 N M step.L cutF cutN cutOut X Sf Sn Bad r
    (by linarith) A o hAo h regular profile hLive χ δ W0 hδpos hδt hW ht hχ
    hs.1 hs.2.2 (hu.2.1 h) (hv.2.1 h) hQ (hu.2.2 h) hplateau hProfileF hProfileB
  exact firstUnaffectedPrimitiveDelay (X h) Af Ab Ac Aff Flag Rinner
    (actualInnerSeeds Sites r A).card δ W0 Lcap E Bdef c count0 count1 hcdc ht.le hE hDef hDelay

end Step17Source.Occupied.HardTwo
