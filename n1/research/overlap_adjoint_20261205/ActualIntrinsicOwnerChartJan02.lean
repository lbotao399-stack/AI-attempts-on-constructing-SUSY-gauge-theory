import ActualIntrinsicTracePhysicalChartJan02
import ActualIntrinsicTraceCoefficientIntegralJan02
import ActualIntrinsicLocalCoveredJan02
import ActualIntrinsicPhysicalRareDecodeJan02
import ActualIntrinsicLocalOwnerScalarJan02
import ActualExplicitGaugeOwnerOptionalJan02
import ActualOldNativeRawReverseLikelihoodKeys432

/-! Actual mandatory owner roster and numerical owner value
on the canonical local raw seed completion and one actual
physical chart. Keep every physical Bad(V) globally for the
actual full Gram, but select only this intrinsic leaf's true
raw owner component sets for the original mandatory product. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualChosenSeedSector851 XuGap.ActualOutputBadMagnitudeCoverage851
open XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedComponentIntegrated851
open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualSixPhysicalRows851
open XuGap.ActualOldReversePhysicalOwnerGeometryValues432 XuGap.ActualPhysicalRowPriceBinding851
open XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalWindowResidual851
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualGeneratedMandatorySplit851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read I J K:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J][DecidableEq K]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "P"=>S.template
local notation "C"=>P.common
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)(cut:ℕ)(Qcopy:Config M.val)
variable (q:ActualIntrinsicSeedBitQueryJan02
  (F:=RegisteredFace N.val)(B:=RegisteredBond M.val)(Site:=NativeSite M.val))
variable (r:ℝ)(UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (raw:Finset (Link N.val))(colored:Finset (Link N.val×Fin 3))
variable (y:ℝ)(hy:0<y)
local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "Cc"=>RegisteredFace M.val
local notation "Ccpl"=>RegisteredComplement M.val
local notation "H"=>ActualFirstSignedChannel432
local notation "RawSeed"=>F⊕(B⊕NativeSite M.val)
local notation "X"=>actualExplicitCopiedInputQJan02 P V v cut Qcopy actualFirstIdentityChannel432
local notation "Bad"=>actualOutputBadSites X
local notation "Seed"=>↥(actualChosenSeeds q.fineYes q.noiseYes Bad)
local notation "sites"=>generatedSeedSites X C.gaugeStep.L (id:NativeSite M.val→NativeSite M.val)
  q.fineYes q.noiseYes Bad
local notation "Tree"=>S.tree
local notation "Owner"=>originalFullSeedComponent851 sites r
local notation "A"=>actualIntrinsicTraceChartJan02 P V T v cut Qcopy q r UF dchart cfrozen χfrozen raw colored y hy
local instance : DecidableEq Owner:=Classical.decEq _

/-- Exactly the original true full owner of the canonical local
seed completion, encoded as its complete physical seed key set. -/
def actualIntrinsicCanonicalOwnerRawJan02(o:Owner):Finset RawSeed:=by
  classical
  exact (Finset.univ.filter (fun s:Seed=>originalFullSeedOwner851 sites r s=o)).image Subtype.val

variable (ownerKeys:Finset (Finset RawSeed))
def actualIntrinsicCanonicalOwnerRosterJan02:Finset Owner:=by
  classical
  exact (Finset.univ.image (originalFullSeedOwner851 sites r)).filter
    (fun o=>actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r o∈ownerKeys)

/-- This exact local presence check cannot silently discard a
required mandatory owner. Outside components have no factor
unless their original complete raw owner set is selected. -/
def actualIntrinsicCanonicalOwnerPresenceJan02:Prop:=
  (actualIntrinsicCanonicalOwnerRosterJan02 S V v cut Qcopy q r ownerKeys).image
    (actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r)=ownerKeys

/-- Intrinsic raw owner identity separates actual nonempty
canonical connected components, no numerical equality used. -/
theorem actualIntrinsicCanonicalOwnerRawInjectiveJan02(o p:Owner)
    (ho:o∈actualIntrinsicCanonicalOwnerRosterJan02 S V v cut Qcopy q r ownerKeys)
    (h:actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r o=
       actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r p):o=p:=by
  classical
  have hm: o∈Finset.univ.image (originalFullSeedOwner851 sites r):=
    (Finset.mem_filter.mp ho).1
  obtain ⟨s,_,hs⟩:=Finset.mem_image.mp hm
  have hr:s.val∈actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r o:=by
    unfold actualIntrinsicCanonicalOwnerRawJan02
    exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
  rw [h] at hr
  unfold actualIntrinsicCanonicalOwnerRawJan02 at hr
  obtain ⟨s',hs',he⟩:=Finset.mem_image.mp hr
  have hq:s'=s:=Subtype.ext he
  subst s'
  exact hs.symm.trans (Finset.mem_filter.mp hs').2

variable (KPacking:ActualExplicitOriginalPackingJan02 N K)(Klocal:Finset K)
local notation "covered"=>actualExplicitOriginalCoveredJan02 KPacking Klocal
local notation "anchorsTag"=>actualOldReverseLikelihoodAnchors432 (m:=M.val)
local notation "OG"=>explicitOwnerGeometry S V T v Qcopy cut sites r anchorsTag covered
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box0"=>(Fin 4→Fin C.gaugeStep.L)
local instance : Nonempty Box0:=⟨fun _=>⟨0,C.gaugeStep.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin C.gaugeStep.J→Box0)→TagB)
variable (δF δQ:ℝ)(hδ:δQ≤1)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "Cn"=>4*((2*(C.gaugeStep.J+3)*C.gaugeStep.L+1:ℕ):ℝ)
local notation "G"=>actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
variable (j0:ℝ)(β:ℂ)(χowner rho:ℝ→ℝ)(δ W cchart:ℝ)

/-- Exact original moving input on the canonical chart and
the same actual shared raw tag tuple; the native original
endpoint relative-likelihood evaluator reads this same U. -/
def actualIntrinsicOwnerMovingInputJan02:=
  actualOldReverseHeldTaggedMovingInput432 G A a b hδ C.gaugeHs C.gaugeStep
    C.row v V C.cutC cut

/-- Literal original owner record, identical fields to
actualExplicitFreshOwnerValuesJan02 on the canonical actual
selected seed and local selected K support. No independent
numeric owner/predictor factor or external fitted Aflat. -/
def actualIntrinsicCanonicalOwnerValuesJan02:
    ActualOwnerValues (Z:=A.used→ℝ)(F:=F)(B:=B)(C:=Cc)(K:=Ccpl)
      (A:=InputRow F B)(H:=H)(De:=Link N.val)(Tag:=ActualOldReverseLikelihoodKey432 M.val)
      (Pr:=ActualOldOwnerProfileKey432 F B N.val):=
  let U:=actualIntrinsicOwnerMovingInputJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
    raw colored y hy axialDecode member decode δF δQ hδ a b
  let Aflat:=actualExplicitSameTableFlatGramJan02 P V T v cut r dchart cfrozen χfrozen
  { rows:=fun z h=>(U z h).eval,
    cur:=actualOldReverseHeldWeightedAffineCurrent432 A,
    mean:=fun _=>actualOldReverseHeldWeightedAffineMean432 A,
    sg:=fun _=>actualOwnerComplexChartSg432 j0 β,
    detLog:=fun _ e=>((-actualFirstPhysicalDeterminantNegativeLog432
      (fullSelectedGram A.w A.rows) Aflat
      (actualOldReversePhysicalAllWindows432 C.gaugeStep.L r)
      (actualOldReversePhysicalAllWindows432 C.gaugeStep.L r) (.localPair e):ℝ):ℂ),
    profile:=fun z=>actualOldOwnerProfileValue432 (U z actualFirstIdentityChannel432)
      χowner rho δ W cchart q.fineYes q.noiseYes covered
      (actualOldIncomingFlagBad432 (A.rawNative z) v.t)
      (actualActiveLink sites C.gaugeStep.L r Tree)
      (actualOldOccupiedHeldPhysicalRadius432 A z),
    likelihood:=fun z=>actualOldNativeRawReverseLikelihoodKey432 G (A.rawNative z) a b }

/-- Direct numerical mandatory product of original local
raw owner sets. Call only after original owner presence;
no conditional renormalization or outside owner value. -/
def actualIntrinsicMandatoryOwnerFactorJan02
    (z:A.used→ℝ):ℂ:=
  ∏o∈actualIntrinsicCanonicalOwnerRosterJan02 S V v cut Qcopy q r ownerKeys,
    actualOldReverseSelectedOwnerFactor432 OG
      (actualIntrinsicCanonicalOwnerValuesJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
        raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b j0 β χowner rho δ W cchart)
      β o z


/-- Canonical actual physical default raw source and rare
ordinal decoder, reusing the actual same copied input and
same sampled raw predictor G. No external hardRaw callback. -/
def actualIntrinsicCanonicalDefaultRareJan02
    (guard:ActualExplicitLocalGuardTraceJan02 (Site N.val) (Link N.val))
    (variant:Option (Bool×Option ℕ))
    (default:Option (ActualOldOwnerProfileKey432 F B N.val))(rep:Option ℕ):=
  actualIntrinsicPhysicalRareDecodeJan02 (M:=M)
    (C:=Cc)(K:=Ccpl) (actualActiveLink sites C.gaugeStep.L r Tree)
    (fun p=>actualOldCurrentDefaultRawReads432 G X p)
    guard variant default rep

variable {Ticket γ Out:Type}[DecidableEq Ticket][Fintype γ][Fintype Out][LinearOrder Out]
variable (opt:Finset Ticket)(ratioKey:γ↪Ticket)
variable (ratio:γ→(A.used→ℝ)→ℂ)(optional:Ticket→(A.used→ℝ)→ℂ)
variable (rare:(A.used→ℝ)→ℂ)
variable (assigned:(A.used→ℝ)→Finset Out→ℂ)

/-- Bind the actual mandatory owner directly to the actual
canonical chart Gaussian. Not an arbitrary supplied owner
score: the known original raw owner/row factor is used here.
The other three literal primitive physical source receivers
bind ratio/optional dispatch, rare and assigned separately. -/
def actualIntrinsicCanonicalOwnerTraceIntegralJan02:CoeffExt (Out:=Out):=
  actualIntrinsicTraceIntegralJan02 A y β (fun z o=>
    actualIntrinsicMandatoryOwnerFactorJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
      raw colored y hy ownerKeys KPacking Klocal axialDecode member decode δF δQ hδ a b
      j0 β χowner rho δ W cchart z *
    (∏g:γ,ratio g z)*
    (∏k∈opt \ Finset.univ.image ratioKey,optional k z)*rare z*assigned z o)


end
end Step17Source.Occupied.Marked
