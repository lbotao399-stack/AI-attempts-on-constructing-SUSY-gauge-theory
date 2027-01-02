import ActualFirstCanonicalAffectedNumerical432
import ActualFirstCanonicalSelectorClosure432
import ActualFirstCanonicalUnaffectedNumerics432
import ActualFirstLocalNumericalLeaves432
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
open XuGap.ActualAffectedNativeFineBound851 XuGap.ActualOwnerAllFlaggedMagnitude851
  XuGap.ActualOutputBadMagnitudeCoverage851 XuGap.ActualNativeOwnerFineCount851
open scoped BigOperators Matrix
variable (N M:ℕ+)(cutN:Paper.Lattice N)(cutF:Paper.Lattice(N*2))(cutOut:Paper.Lattice M)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (order:Site M.val→FrameOrder)
local notation "Rect"=>RawTopNativeStationaryRect432 step
local notation "Digits"=>ActualFirstVariableOffsetChoice step.L step.J
local notation "T"=>rawTopNativeStationaryTable432 step hNM order
local notation "decodeA"=>(fun (_:Site M.val)(x:Rect×FrameOrder)=>x)
local notation "member"=>(fun (_:Link M.val)(d:Digits)=>T.member d)
local notation "decodeB"=>(fun (_:Link M.val)(d:Digits)=>d)
local notation "P"=>rawTopNativeStationaryRadius432 step
local notation "p"=>2*P+1
local notation "K"=>2*step.J+8

variable (δF δQ Cn:ℝ)
variable (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(v:ActualPhysicalRowScalars)
  (U Ubar:Config(N*2).val)(W:Config M.val)
  (a:Site M.val→Rect×FrameOrder)(b:Link M.val→Digits)(R:ℕ)(hδ:0<δQ)(hδ1:δQ<1)(hCn:0≤Cn)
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

variable (hk0:box0.k=k)
variable (δf c:ℝ)(Rinner:ℕ)
local notation "Kinc"=>(2*((K+2)+8)+1)^4
variable (leaf:ActualFirstLocalNumericalLeaves (X h) Af Ab Ac Aff δf W0 δc Tbig c μ Daff Rinner Kinc box0)
local notation "Ccarry"=>2*carryCap (X h) leaf.Lcap
local notation "V"=>Ccarry*(X h).t
local notation "Cf"=>Ccarry*(3*leaf.Bfine*(Real.sqrt (X h).cd+leaf.Cpath)+
    (Real.sqrt (X h).cdc+leaf.Lccol)*box0.Lfc)+2*(X h).bc*box0.Lfc
local notation "Cn0"=>Ccarry*(3*leaf.Bnoise*Real.sqrt (X h).κ+
    (Real.sqrt (X h).cdc+leaf.Lccol)*box0.Lnc)+2*(X h).bc*box0.Lnc
local notation "Ca"=>((X h).cdc+3*Ccarry^2*leaf.BdefAbs+
    Ccarry*(6*leaf.BrowF*max (Real.sqrt (X h).cd) leaf.Cpath+
      12*W0*leaf.BrowN*Real.sqrt (X h).κ+
      6*max (Real.sqrt (X h).cdc) leaf.Lcrow*(box0.Lfr+2*W0*box0.Lnr))+
    2*(X h).bc*(box0.Lfr+2*W0*box0.Lnr))*(6*(2*(Daff:ℝ)+1)^4)
local notation "med"=>actualFirstFlagMedWitness432 M cutOut h
local notation "fine"=>actualFirstFlagFineWitness432 N M step.L cutF cutN h (K+2)
local notation "noise"=>actualFirstFlagNoiseWitness432 M cutOut h

/-- Actual one physical local primitive record. Independent Box
is the earlier generated canonical nonlinear source. All final
lookup/aggregate fields are derived here, not supplied as record
inputs. Only actual row/weak-Taylor/schedule numerical leaves remain.
Source candidate, complete native elaboration not yet established. -/
def firstCanonicalActualLocalPrimitives432
    (hR:(R:ℝ)≤r/100000)(hPatch:((K+2:ℕ):ℝ)≤r)
    (hD:(Daff:ℝ)≤18*r)(hDbox:(K+2)+4≤Daff)(hDnoise:4≤Daff)
    (hRinner:2*r≤(Rinner:ℝ))
    (hDelaySelector:4*((X h).rsel*Real.log (2/(X h).t))≤r/50)
    (hBad:Bad=actualOutputBadSites (X idH))
    (χ:ℝ→ℝ)(ht0:0<(X idH).t)(hχ:∀u,4≤u→χ u=0)
    (hplateau:∀z,0≤z→z≤1→χ z=1)
    (profile:Pr→ℂ)(hLive:∀l∈queries,profile l≠0)
    (hProfileF:∀f:RF,f∉Sf→profile (.inl f)=
      (smallProfile χ (δf*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (hProfileB:∀b:RB,b∉Sn→profile (.inr (.inl b))=
      (smallProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup b)):ℂ))
    (hProfileFlarge:∀f:RF,f∈Sf→profile (.inl f)=
      (largeProfile χ (δf*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (hProfileBlarge:∀b:RB,b∈Sn→profile (.inr (.inl b))=
      (largeProfile χ (W0*(X idH).t) (chord ((X idH).noiseGroup b)):ℂ))
    (hLiveH1:∀l∈generatedLikelihoodRows Sites r o (actualFirstTagAnchors432 M),
      actualFirstRawTaggedLikelihood432 N M step.L step.J cutN T step.hL hNM
      decodeA member decodeB δF δQ Cn Up a b l≠0)
    (hM:2≤M.val)(hJ:0<step.J)(hLarge:p+2*step.L≤N.val)
    (hodd:2*((step.L-1)/2)=step.L-1)
    (hSmallPredictor:96*(p:ℝ)^10*(8*δf*(X idH).t)<δF):
    LocalPrimitives (X h) Af Ab Ac Ak Flag c μ := by
  classical
  have shape:=firstCanonicalActualRawFaceShape432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 h
  have closure:=firstCanonicalActualSelectorClosure432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular
    hR leaf.hs hDelaySelector χ δf leaf.hδf leaf.hδstrict ht0 hχ profile hLive hProfileF
  have flags:=firstCanonicalFlagWitnessFromIndependentBox432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A h
    W0 δc μ Tbig box0 hb hbd hBad leaf.hT.le leaf.htT leaf.hTnoise leaf.hSmallBox
  have hCcarry:0≤Ccarry:=by have h0:=carryCapNonneg (X h) leaf.Lcap;positivity
  have hV:0≤V:=mul_nonneg hCcarry leaf.ht.le
  have hcarry:=firstCanonicalActualCarry432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 h leaf.Lcap leaf.hL leaf.hTc leaf.hfit leaf.hell
  have hNoLarge:=firstCanonicalActualUnaffectedNoLarge432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 Sf Sn Bad r A h Daff Tbig W0 δc μ box0 hb hbd
    leaf.hT.le leaf.htT leaf.hTnoise leaf.hSmallBox hDbox hDnoise
  have hAf:Aff⊆Ac:=Finset.filter_subset _ _
  have hmfcol:∀p:FC RF,∑ q:CC C,|(X h).M (.inl p) q|≤leaf.Bfine:=by
    rintro ⟨p,i,a⟩
    exact leaf.hMf p i a
  have hmncol:∀p:BC RB,∑ q:CC C,|(X h).M (.inr p) q|≤leaf.Bnoise:=by
    rintro ⟨b0,a⟩
    exact leaf.hMn b0 a
  have hAffected:=firstCanonicalAffectedNumericalFromActualRows432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ hδ1 hCn Sf Sn Bad r hr A o hAo h regular hR hPatch
    χ δf W0 leaf.hδf leaf.hδstrict.le leaf.hW ht0 hχ profile hLive hProfileF hProfileB
    Daff Tbig δc μ box0 hb hbd hk0 Ccarry leaf.BdefAbs leaf.BrowF leaf.Bfine leaf.BrowN leaf.Bnoise
    leaf.Cpath leaf.Cpath leaf.Lcrow leaf.Lccol hD leaf.htT leaf.hTnoise leaf.hTc leaf.hfit leaf.htcSmall
    leaf.hcdc leaf.hbc0 hCcarry leaf.hDefAbs leaf.hBrF leaf.hBf leaf.hBrN leaf.hBn
    leaf.hC leaf.hC leaf.hLcr leaf.hLcc hcarry (fun q _=>leaf.hDefFull q)
    (fun q _=>leaf.hMfrow q) hmfcol (fun q _=>leaf.hMnrow q) hmncol leaf.hrow leaf.hcol
    leaf.hellcRow leaf.hellcCol hLiveH1 hM hJ hLarge hodd hSmallPredictor
  have hdelay:=firstCanonicalActualUnaffectedDelay432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 Sf Sn Bad r hr A o hAo h regular Daff Tbig W0
    χ δf leaf.hδf leaf.hδstrict.le leaf.hW ht0 hχ hplateau
    profile hLive hProfileFlarge hProfileBlarge Rinner hRinner leaf.Lcap leaf.E leaf.BdefSmall c
    leaf.hcdc leaf.hE leaf.hDefSmall leaf.hDelay
  have hCf:0≤Cf:=by
    have h1:=leaf.hBf;have h2:=leaf.hC;have h3:=leaf.hLcc;have h4:=box0.hLfc;have h5:=leaf.hbc0
    positivity
  have hCn:0≤Cn0:=by
    have h1:=leaf.hBn;have h2:=leaf.hLcc;have h3:=box0.hLnc;have h4:=leaf.hbc0
    positivity
  have hCa:0≤Ca:=by
    have h1:=leaf.hcdc;have h2:=leaf.hDefAbs;have h3:=leaf.hBrF;have h4:=leaf.hBrN
    have h5:=leaf.hC;have h6:=leaf.hLcr;have h7:=box0.hLfr;have h8:=box0.hLnr
    have h9:=leaf.hW;have h10:=leaf.hbc0
    positivity
  let p0:BeforeActualBoxPrimitives (X h) Af Ab Ac Ak Flag c μ := {
    Aff:=Aff
    δf:=δf
    W:=W0
    δc:=δc
    Lcap:=leaf.Lcap
    Bfine:=leaf.Bfine
    Bnoise:=leaf.Bnoise
    Cpath:=leaf.Cpath
    T:=Tbig
    Cf:=Cf
    Cn:=Cn0
    Ca:=Ca
    V:=V
    E:=leaf.E
    Bdef:=leaf.BdefSmall
    Kinc:=Kinc
    med:=med
    fine:=fine
    noise:=noise
    hcd:=leaf.hcd
    hκ:=leaf.hκ
    hcdc:=leaf.hcdc
    hbf:=leaf.hbf
    ht:=leaf.ht
    hs:=leaf.hs
    hTc:=leaf.hTc
    hfit:=leaf.hfit
    hL:=leaf.hL
    hBf:=leaf.hBf
    hBn:=leaf.hBn
    hC:=leaf.hC
    hδc:=leaf.hδc
    hbc:=leaf.hbc
    hδf:=leaf.hδf.le
    hW:=leaf.hW
    hc:=leaf.hc
    hell:=leaf.hell
    hMf:=leaf.hMf
    hMn:=leaf.hMn
    hpreQuad:=leaf.hpreQuad
    hpreLinear:=leaf.hpreLinear
    hpreOmit:=leaf.hpreOmit
    hpreNoise:=leaf.hpreNoise
    hrow:=leaf.hrow
    hcol:=leaf.hcol
    hface:=shape.1
    hd:=shape.2
    hOwner:=closure.1
    hClosure:=closure.2
    hT:=leaf.hT
    htT:=leaf.htT
    hWT:=by linarith [mul_pos leaf.hW leaf.ht,leaf.hTnoise]
    hCover:=flags.1
    hMed:=flags.2.1
    hFineFlag:=flags.2.2.1
    hNoiseFlag:=flags.2.2.2
    hCountW:=leaf.hCountW
    hCountF:=leaf.hCountF
    hCountB:=leaf.hCountB
    hCountC:=leaf.hCountC
    hAff:=hAf
    hV:=hV
    hCarry:=hcarry
    hSmall:=leaf.hSmall
    hDef:=leaf.hDef
    hNoLarge:=hNoLarge
    hCf:=hCf
    hCn:=hCn
    hCa:=hCa
    hFine:=leaf.hFine
    hNoise:=leaf.hNoise
    hLargeFine:=leaf.hLargeFine
    hLargeNoise:=leaf.hLargeNoise
    hNumericalAffected:=hAffected
    hDelayedUnaffected:=hdelay }
  -- Same actual independent Box, now only coerce its scalar indices.
  exact completeActualPrimitiveFromBox432 (X h) Af Ab Ac Ak Flag c μ p0
    (IndependentActualBoxFields.asPrevious (X h) p0 box0)

end Step17Source.Occupied.HardTwo
