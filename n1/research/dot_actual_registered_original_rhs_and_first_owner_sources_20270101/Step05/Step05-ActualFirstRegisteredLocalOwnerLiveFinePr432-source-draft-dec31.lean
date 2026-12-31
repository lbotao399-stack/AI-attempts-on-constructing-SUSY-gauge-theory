import Step05ActualFirstRegisteredLocalOwnerFineClosure432
import Step05ActualFirstOriginalPhysicalPrRoster432
import ActualOldSignedBoxChosenOwner432

/-! Actual first local H2 fine-closure prerequisites from the
same original live owner mandatory fine Pr profile. Only the
original complete local required query is paid, not all global
strong rows. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualCompleteFineReserve851 XuGap.ActualFailedSelectorWitnessPrice851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.NativeSchwartz
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "H" => ActualFirstSignedChannel432
local notation "idH" => actualFirstIdentityChannel432
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RB)(C:=C)(K:=K))
variable (Sf:Finset RF)(Sn:Finset RB)(Bad:Finset(NativeSite M.val))
local notation "Sites" => firstGeneratedSeedSites N M L cutF cutN X idH id Sf Sn Bad
variable (r:ℝ)(hr:0≤r)(A:ActualInnerComponent Sites r)
variable (o:originalFullSeedComponent851 Sites r)(hAo:A∈actualInnerOwnersOfFull Sites r o)(h:H)
local notation "Anchor" => actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutF (cutN+1) h
local notation "Af" => actualFirstInnerFineRows432 Sites r A Anchor
variable (regular:Finset(Link (N*2).val))
local notation "Pr" => ActualFirstOriginalPhysicalPr432 N RF RB regular
local notation "kind" => actualFirstOriginalPrKind432 N regular
local notation "anchors" => actualFirstOriginalPrAnchors432 N M L (X idH) cutF cutN regular
local notation "queries" => generatedProfileRows Sites r o kind anchors

theorem actualFirstRegisteredLocalOwnerLiveFinePr432
    (χ:ℝ→ℝ)(δ:ℝ)(hδ:0<δ)(ht:0<(X idH).t)(hχ:∀z,4≤z→χ z=0)
    (hF:∀q,(X idH).fx q=q.1∧(X idH).fμ q=orderedFaceAxis q.2 0∧(X idH).fν q=orderedFaceAxis q.2 1)
    (profile:Pr→ℂ)
    (hLive:∀l∈queries,profile l≠0)
    (hProfile:∀f:RF,f∉Sf→profile (.inl f)=
      (smallProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ))
    (p:RF)(hp:p∈Af)(q:RF)(hclose:dist (Anchor p) (Anchor q)≤r/50)
    (hq:actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h q∉Sf):
    chord ((X idH).fineGroup (actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h q))
      ≤2*δ*(X idH).t:=by
  classical
  let f:=actualFirstRawSignedFaceEquiv432 N cutF (cutN+1) h q
  let l:Pr:=.inl f
  have hi:Anchor q∈anchors l:=by
    obtain ⟨hx,hi,hj⟩:=hF f
    simpa [l,actualFirstOriginalPrAnchors432,f,hx,hi,hj] using
      actualFirstRawSignedAnchorIncident432 N M L cutN cutF (cutN+1) h q
  have hquery:l∈queries:=by
    unfold generatedProfileRows
    apply actualOldInnerNearbyMandatory432 Sites r A hr o hAo (Anchor p) (Anchor q)
      ((actualFirstInnerFineRowsMem432 Sites r A Anchor p).mp hp) kind anchors l
    · exact hi
    · simp [l,actualFirstOriginalPrKind432,OriginalShortMandatoryKind851.radius]
      rw [dist_comm]
      linarith
  have hsmall:smallProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f))≠0:=by
    intro hz
    apply hLive l hquery
    rw [show profile l=(_ :ℂ) from hProfile f hq,hz]
    simp
  have hu:=actualSmallProfileUpper χ (δ*(X idH).t) _ (mul_pos hδ ht) hχ hsmall
  simpa [f,mul_assoc] using hu

/-- The physical original five-kind Pr bank in the raw held
chart evaluates an unlisted fine profile by its one literal
small factor. Other original five-kind inputs remain unchanged. -/
theorem actualFirstRegisteredPrUnlistedFine432
    (χ:ℝ→ℝ)(δ W:ℝ)(qEligible:NativeSite (N*2).val→Bool)
    (qValue:NativeSite (N*2).val→ℂ)
    (chart haar:ActualFirstOriginalRegularLink432 N regular→ℝ)
    (f:RF)(hf:f∉Sf):
    actualFirstOriginalPrValue432 N regular Sf Sn
      (fun p=>actualFirstRawDefaultValue432 (X idH) χ δ W (.inl p))
      (fun b=>actualFirstRawDefaultValue432 (X idH) χ δ W (.inr b))
      qEligible qValue chart haar (.inl f)=
    (smallProfile χ (δ*(X idH).t) (chord ((X idH).fineGroup f)):ℂ):=by
  simp [actualFirstOriginalPrValue432,actualFirstRawDefaultValue432,hf]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRegisteredLocalOwnerLiveFinePr432
#print axioms Step17Source.Occupied.HardTwo.actualFirstRegisteredPrUnlistedFine432
