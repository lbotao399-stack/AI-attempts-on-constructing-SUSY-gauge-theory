import ActualFirstAffectedLiveFinePath432
import Step05ActualFirstRegisteredLocalOwnerLiveFinePr432
import ActualFirstRegisteredPrimitiveGeometry432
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
open XuGap.ActualCompleteFineReserve851 XuGap.ActualFailedSelectorWitnessPrice851
  XuGap.ActualNativeOwnerFineCount851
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


/-- Actual raw native selector membership and retained ell closure
from same local original LIVE Pr; derive physical source closure
on literal same signed registered first matrix, not hSeed global. -/
theorem firstCanonicalActualSelectorClosure432
    (hR:(R:ℝ)≤r/100000)(hs:0<(X h).rsel)
    (hdelay:4*((X h).rsel*Real.log (2/(X h).t))≤r/50)
    (χ:ℝ→ℝ)(δ:ℝ)(hδpos:0<δ)(hδt:2*δ<1)
    (ht:0<(X idH).t)(hχ:∀u,4≤u→χ u=0)
    (profile:Pr→ℂ)(hLive:∀l∈queries,profile l≠0)
    (hProfileF:∀f:RF,f∉Sf→profile (.inl f)=
      (smallProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ)):
    (∀p∈D (X h),p∈Af→∃q∈S (X h),q∈Af∧
      p∈ball (X h).df q ((X h).rsel*Real.log (chord ((X h).fineGroup q)/(X h).t)))∧
    (∀p∈D (X h)∩Af,∀a:Fin 3,∀q:RF×Fin 3,q.1∉Af→
      (X h).t<chord ((X h).fineGroup q.1)→(X h).ell (p,a) q=0) := by
  classical
  have hReg:=firstActualSignedRegisteredPathInput432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 h
  have hu:=actualFirstRawTaggedRegisteredIdentityClosure432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM decodeA member decodeB δF δQ Cn hc sc step v U Ubar W a b hδ1.le R
  have hShape:=actualFirstRawTaggedAllChannelRegisteredShape432 N M step.L step.J cutN cutF cutOut
    T step.hL hNM decodeA member decodeB δF δQ Cn hc sc step v Up
    (actualNativeFieldToPaper (N*2) cutF Ubar) (actualNativeFieldToPaper M cutOut W) a b hδ1.le R
  have hSmallLocal:∀p∈Af,∀q:RF,dist (AnchorF p) (AnchorF q)≤r/50→
      (actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h q)∉Sf→
      chord ((X idH).fineGroup (actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h q))≤
        2*δ*(X idH).t:=by
    intro p hp q hd hq
    exact actualFirstRegisteredLocalOwnerLiveFinePr432 N M step.L cutF cutN X Sf Sn Bad r
      (by linarith) A o hAo h regular χ δ hδpos ht hχ (hShape.1 idH) profile hLive
      hProfileF p hp q hd hq
  exact actualFirstRegisteredLocalOwnerFineClosure432 N M step.L cutF cutN hNM X Sf Sn Bad r
    (by linarith) A h hc sc step v (X h).U UcopyH (X h).V (X h).Q R hR hReg hShape.1
    (hu.2.1 h) (hu.2.2 h) ht hs hdelay δ hδt hSmallLocal

/-- Actual same raw native face key and face distance, not the
oriented anchor projection (which can identify multiple faces). -/
theorem firstCanonicalActualRawFaceShape432:
    Function.Injective(fun p:RF=>((X h).fx p,(X h).fμ p,(X h).fν p)) ∧
    (∀p q:RF,(X h).df p q=faceDist (fineAnchor (X h)) p q) := by
  have hReg:=firstActualSignedRegisteredPathInput432 N M cutN cutF cutOut step hNM order δF δQ Cn
    hc sc v U Ubar W a b R hδ1 h
  simpa only [←hReg] using And.intro (actualFirstRegisteredPrimitiveFaceInjective432 N M hc sc step v cutF cutN
    (X h).U UcopyH (X h).V (X h).Q R)
    (actualFirstRegisteredPrimitiveFaceDistance432 N M hc sc step v cutF cutN
    (X h).U UcopyH (X h).V (X h).Q R)

end Step17Source.Occupied.HardTwo
