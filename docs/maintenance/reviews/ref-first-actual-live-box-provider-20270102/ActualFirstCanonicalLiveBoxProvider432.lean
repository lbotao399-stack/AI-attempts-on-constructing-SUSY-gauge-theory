import Step05ActualNativeCanonicalRectangle432
import Step05ActualFirstSignedRawTaggedLiveBoxFromProfiles432
import Step05ActualFirstRawTiledMIDBoxPrice432
import ActualOldRawSharedLiftRectangularMember432

/-! Substitute the literal original top −1 rectangle, decoder
and actual local selected Pr/H1 into the real signed all-array
Box theorem. No hBox receiver or arbitrary table equality.
Source candidate, not an elaboration receipt. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.NativeSchwartz XuGap.ActualNativeCurvatureChord851 XuGap.ActualAffectedCoarseBoxPrice851
  XuGap.ActualChosenSeedSector851
open scoped BigOperators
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

theorem firstCanonicalLiveBoxWidth432:p+2*step.L≤K*step.L:=by
  have hL:=step.hL
  unfold rawTopNativeStationaryRadius432
  have hpos:1≤(step.J+3)*step.L:=Nat.succ_le_of_lt (Nat.mul_pos (by omega) hL)
  calc
    2*((step.J+3)*step.L-1)+1+2*step.L ≤
      2*((step.J+3)*step.L)+2*step.L := by omega
    _=(2*step.J+8)*step.L := by ring

theorem firstCanonicalLiveBoxSampleCap432:step.J*((step.L-1)/2)≤(p-1)/2:=by
  have hp:(p-1)/2=P:=by omega
  rw [hp]
  have hL:=step.hL
  have hx:(step.L-1)/2≤step.L:=by omega
  calc
    _≤step.J*step.L:=Nat.mul_le_mul_left _ hx
    _≤P:=by
      unfold rawTopNativeStationaryRadius432
      rw [Nat.add_mul]
      omega

def firstCanonicalLiveBoxPatchEquiv432:Rect≃ActualOldFramePatchIndex432 p:=Equiv.refl _

theorem firstCanonicalLiveBoxPatchLift432(i:Rect):
    actualOldFramePatchOffset432 p (firstCanonicalLiveBoxPatchEquiv432 step i)=T.lift i:=by
  funext j
  have hp:(p-1)/2=P:=by omega
  simp [firstCanonicalLiveBoxPatchEquiv432,actualOldFramePatchOffset432,
    rawTopNativeStationaryTable432,rawTopNativeStationaryRectLift432,hp]

theorem firstCanonicalLiveBoxMember432(e:Link M.val)(d:D):
    T.lift (member e (decodeB e d))=actualOldOrderedOffset432 step.L step.J d:=by
  rw [actualOldOrderedOffsetSameVariable432]
  exact T.memberLift d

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

/-- Every actual OWNED coarse face receives the same original
canonical full nonlinear Box, using local live profile/H1.
Choice x=its oriented physical anchor and d=0 removes the
separate nearby hypothesis. All raw/signed choices remain. -/
theorem firstCanonicalOwnedLiveBox432
    (hLiveH1:∀l∈generatedLikelihoodRows Sites r o (actualFirstTagAnchors432 M),
      actualFirstRawTaggedLikelihood432 N M step.L step.J cutN T step.hL hNM
      decodeA member decodeB δF δQ Cn Up a b l≠0)
    (χ:ℝ→ℝ)(δ:ℝ)(hδpos:0<δ)(ht:0<(X idH).t)(hχ:∀q,4≤q→χ q=0)
    (profile:Pr→ℂ)(hLive:∀l∈queries,profile l≠0)
    (hProfile:∀f:RF,f∉Sf→profile (.inl f)=
      (smallProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (hM:2≤M.val)(hJ:0<step.J)(hLarge:p+2*step.L≤N.val)
    (hodd:2*((step.L-1)/2)=step.L-1)
    (hSmall:96*(p:ℝ)^10*(8*δ*(X idH).t)<δF)
    (hPatch:((K+2:ℕ):ℝ)≤r)
    (z:C×Fin 3)(hz:actualInnerMask Sites r A (AnchorC z.1)=true):
    let box:=actualFirstSignedIdentityFineBox432 N M cutF cutN cutOut h
      (actualFirstRegisteredRawTiledBox432 N M cutF cutN step.L (K+2))
    let bd:=actualFirstSignedIdentityNoiseBox432 M cutOut h actualOldCoarseBoundarySet432
    let k:=actualOldFullBoxCoef432 step.L K Cn δQ
    chord ((X h).coarseGroup z.1)≤fineBoxValue (X h) box k z+noiseBoxValue (X h) bd z:=by
  exact actualFirstSignedRawTaggedLiveBoxFromProfiles432 N M cutN cutF cutOut T
    decodeA member decodeB δF δQ Cn hc sc v U Ubar W a b R hδ hδ1 hCn
    Sf Sn Bad r hr A o hAo h regular hLiveH1 χ δ hδpos ht hχ profile hLive hProfile
    hM p K (by positivity) hJ hLarge (firstCanonicalLiveBoxWidth432 step) hodd (firstCanonicalLiveBoxSampleCap432 step)
    (firstCanonicalLiveBoxPatchEquiv432 step) (firstCanonicalLiveBoxPatchLift432 N M step hNM order)
    (firstCanonicalLiveBoxMember432 N M step hNM order) hSmall hPatch
    (AnchorC z.1) hz z 0 (by simp) (by linarith)

end Step17Source.Occupied.HardTwo
