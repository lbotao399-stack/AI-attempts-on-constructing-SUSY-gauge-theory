import ActualExplicitClassicalGaugeCarrierJan02
import B7ActualOldChronologicalOneUsedOwnerValues432
import ActualOldReverseHeldTrueOwnerGeometry432
import B7ActualOldChronologicalOneUsedOptionalDet432
import B7ActualOldGaugeOccupiedFlatScalar432
import B7ActualOldChronologicalOneUsedOptionalShortEnergy432
import B7ActualOldChronologicalOneUsedEllTail432
import B7ActualOldChronologicalOneUsedClassical432
import B7ActualOldChronologicalOneUsedLoopC2432
import B7ActualOldOneUsedOptionalHaar432
import B7ActualOldOptionalDefaultOutsideB432
import B7ActualOldOneUsedRatio432

/-! Actual gauge-only owner geometry, all current optional numerical
tickets and true copied/flat rows. The original global Total table
wrapper is untracked; this explicitly factors its original lower
tracked formulas. It receives the actual original total copied Qcopy
and exactly one actual explicit gauge Used chart A, not an independent
physical/reference field or arbitrary fitted Val. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualRepairReferenceCell851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualOldReversePhysicalOwnerGeometryValues432
  XuGap.ActualOwnerNativeAnchorAffineBind851 XuGap.NativeSchwartz
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedMandatorySplit851 XuGap.ActualRatioEndpointEnvelope851
open scoped BigOperators Matrix

variable {N M : ℕ+}{Read J I Seed : Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S : ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C" => S.template.common
local notation "Tree" => S.tree
variable (V : Config M.val)
variable (T : ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v : ActualPhysicalRowScalars)
variable (Qcopy : Config M.val)
variable (cut : ℕ)(sites : Seed→Finset (NativeSite M.val))(r : ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
variable (A : ActualOrdinaryHeldPhysicalCoordinates N Act (ActualOldAllChannelInputRow432 N M))
local notation "Used" => A.used
local notation "H" => ActualFirstSignedChannel432
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "Cc" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
local notation "Pr" => ActualOldOwnerProfileKey432 F B N.val

/-- Same actual original copied field and total copied predictor;
geometry is a deterministic gauge-only function of these inputs.
No nonzero assertion at unselected rough copied bonds. -/
def explicitCopiedInput (h : H) :
    Input (n:=N.val)(m:=M.val)(F:=F)(B:=B)(C:=Cc)(K:=K) :=
  let Ubar:=actualOldOrdinarySignedCopyNative432 C.gaugeStep C.cutF V h
  registeredOrdinaryInput (actualOldDiagonalHistory432 C.gaugeHs) C.gaugeStep C.row v Ubar Ubar
    (actualOldOrdinarySignedNativeField432 M C.cutC V h)
    (actualOldOrdinarySignedNativeField432 M C.cutC Qcopy h) cut

variable (anchorsTag : ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
variable (covered : Site N.val→Bool)

/-- Literal original owner geometry construction, actual signed
oriented anchors, fixed true physical dQ read lists and original
frozen roster. The actual total copied reference Qcopy is required
from the same chart source, not a fresh moving raw Q(U) sample. -/
def explicitOwnerGeometry :=
  let Xref:=explicitCopiedInput S V v Qcopy cut
  let active:=actualActiveLink sites C.gaugeStep.L r Tree
  actualOldReverseSignedChartOwnerGeometry432 Xref C.cutF C.cutC sites r C.gaugeStep.L Tree
    (fun h=>actualOldOrdinaryPhysicalFinePotential432 C.cutF h cut) T.physicalDQReads
    (fun _ p=>p.1) (fun _=>(1/384:ℝ))
    (actualOldReverseFrozenRoster432 sites r C.gaugeStep.L Tree)
    (fun e=>nativeCenteredParent (m:=M.val) C.gaugeStep.L e.1)
    (actualOldDetPhysicalAnchors432 (m:=M.val) C.gaugeStep.L) anchorsTag
    (actualOldOwnerProfileAnchors432 (Xref actualFirstIdentityChannel432)
      C.gaugeStep.L covered active)
    actualOldOwnerProfileKind432

local notation "OG" => explicitOwnerGeometry S V T v Qcopy cut sites r anchorsTag covered

variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box0" => (Fin 4→Fin C.gaugeStep.L)
local instance : Nonempty Box0:=⟨fun _=>⟨0,C.gaugeStep.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin C.gaugeStep.J→Box0)→TagB)
variable (δF δQ Cn:ℝ)(hδ:δQ≤1)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
local notation "Moving" => actualOldReverseHeldTaggedMovingInput432 G A a b hδ C.gaugeHs C.gaugeStep
  C.row v V C.cutC cut
variable (j0:ℝ)(β:ℂ)(Aflat:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
variable (Sf:Finset F)(Sn:Finset B)
variable (bad:(Used→ℝ)→Site N.val→Bool)(rlink:(Used→ℝ)→Link N.val→ℝ)

/-- Direct literal owner values on the exact same A and raw tag
tuple as the explicit occupied source. -/
def explicitOwnerValues :=
  actualOldReverseHeldWeightedOwnerValues432 A Moving j0 β Aflat C.gaugeStep.L r
    χ rho δ W cchart Sf Sn covered bad (actualActiveLink sites C.gaugeStep.L r Tree) rlink
    C.gaugeStep.J (fun (_:Unit)=>rawSiteOK432 G)
    (fun (_:Unit)=>rawSiteEligible432 G) (fun (_:Unit)=>rawBondOK432 G)
    decode (fun _=>()) a b

local notation "OV" =>
  actualOldReverseHeldWeightedOwnerValues432 A Moving j0 β Aflat C.gaugeStep.L r
    χ rho δ W cchart Sf Sn covered bad (actualActiveLink sites C.gaugeStep.L r Tree) rlink
    C.gaugeStep.J (fun (_:Unit)=>rawSiteOK432 G)
    (fun (_:Unit)=>rawSiteEligible432 G) (fun (_:Unit)=>rawBondOK432 G)
    decode (fun _=>()) a b

abbrev ExplicitDetLabel (N : ℕ+) := ActualFirstPhysicalDeterminantLabel432 (Link N.val)

/-- Original structural exclusion of H200 mandatory short pair.
Unchanged long raw/flat and covariance tails. -/
def explicitDetEligible : ExplicitDetLabel N→Prop
  | .localPair e=>¬∃s:Seed,originalFullMandatoryNear851 sites r
      (fun _:Link N.val=>OriginalShortMandatoryKind851.pairedWindowLog)
      (actualOldDetPhysicalAnchors432 (m:=M.val) C.gaugeStep.L) e s
  | _=>True

variable (hY:∀h:H,∀z:Site M.val,
    actualFrameY
      (actualOldOrdinarySignedCopyNative432 C.gaugeStep C.cutF (fun _=>1) h)
      (actualOrderedFrameTable (fineCenter C.gaugeStep.L C.gaugeStep.hL C.hNM z)
        (T.flatSites432 h).lift ((T.flatSites432 h).order z)) 0
        ((T.flatSites432 h).z z)=0)
variable (hnz0:∀b:Link M.val,actualAvg ((T.flatTable432 hY).connector actualFirstIdentityChannel432 b)
  (fun _=>(1:ℝ)/(C.gaugeStep.L:ℝ)^(4*C.gaugeStep.J))≠0)
variable (dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)

/-- Flat determinant reference uses the exact original empty-seed
flat geometry and identity raw field, not actual occupied G/I.
The original normalized flat predictor denominator receipt is
supplied independently for this genuine flat branch. -/
def explicitFlatGram :=
  let sites0:Empty→Finset (NativeSite M.val):=actualOldEmptySeedSites432
  let rows:=actualOldOrdinarySelectedRowsOnPhysicalChart432 (T.flatTable432 hY) C.gaugeHs C.row
    v C.cutC hnz0 cut sites0 r Tree (fun _=>1) dchart cfrozen χfrozen
  fullSelectedGram (actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites0 r Tree) rows

local notation "Gram" => fullSelectedGram A.w A.rows
local notation "Flat" => explicitFlatGram S V T v cut r hY hnz0 dchart cfrozen χfrozen
local notation "Win" => actualOldReversePhysicalAllWindows432 (N:=N) C.gaugeStep.L r
local notation "Dkeep" => {p:ExplicitDetLabel N//explicitDetEligible S sites r p}
local notation "Rraw" => actualOldAnalyticOptionalRawRoster432 sites r OG.fine OG.noise OG.coarse OG.compl
local notation "Rmean" => actualOldAnalyticOptionalMeanRoster432 OG.selected sites r OG.fine OG.noise
local notation "Rhaar" => actualOldOptionalHaarRoster432 (N:=N) (M:=M) C.gaugeStep.L sites r Tree
local notation "QF" => {q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
  actualOldNativeEllTail432 cut q.1 q.2}
local notation "QC" => {q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
  actualOldNativeEllTail432 (cut/C.gaugeStep.L) q.1 q.2}
local notation "K2" => ActualOldLoopC2CoverKey432 N×ActualStationaryHChannel
local notation "K3" => ActualClassicalC3CoverKey432 N×ActualStationaryHChannel
local notation "K4" => ActualClassicalC4CoverKey432 N×ActualStationaryHChannel
variable {γ:Type}[Fintype γ]
variable (lab:γ↪RatioLabel (Link N.val×Fin 3) Act)
variable (hEnds:∀k i,i∈ratioEndpoints (lab k)→i∈Used)
/-- Explicit complete structural ticket family. The untracked old
Total wrapper is replaced; retain precisely its original eleven role
variants, and the original short/raw Boolean as ONE chosen branch.
No inferred eligibility from zero numerical value. -/
inductive ExplicitGaugeOptionalTicket
    (Default Raw Mean Det Haar Fine Coarse Loop C3 C4 Ratio : Type) where
  | default : Default → ExplicitGaugeOptionalTicket Default Raw Mean Det Haar Fine Coarse Loop C3 C4 Ratio
  | rawShort : Raw → ExplicitGaugeOptionalTicket Default Raw Mean Det Haar Fine Coarse Loop C3 C4 Ratio
  | meanShort : Mean → ExplicitGaugeOptionalTicket Default Raw Mean Det Haar Fine Coarse Loop C3 C4 Ratio
  | determinant : Det → ExplicitGaugeOptionalTicket Default Raw Mean Det Haar Fine Coarse Loop C3 C4 Ratio
  | haar : Haar → ExplicitGaugeOptionalTicket Default Raw Mean Det Haar Fine Coarse Loop C3 C4 Ratio
  | fineTail : Fine → ExplicitGaugeOptionalTicket Default Raw Mean Det Haar Fine Coarse Loop C3 C4 Ratio
  | coarseTail : Coarse → ExplicitGaugeOptionalTicket Default Raw Mean Det Haar Fine Coarse Loop C3 C4 Ratio
  | loopC2 : Loop → Bool → ExplicitGaugeOptionalTicket Default Raw Mean Det Haar Fine Coarse Loop C3 C4 Ratio
  | classicalC3 : C3 → Bool → ExplicitGaugeOptionalTicket Default Raw Mean Det Haar Fine Coarse Loop C3 C4 Ratio
  | classicalC4 : C4 → Bool → ExplicitGaugeOptionalTicket Default Raw Mean Det Haar Fine Coarse Loop C3 C4 Ratio
  | ratio : Ratio → ExplicitGaugeOptionalTicket Default Raw Mean Det Haar Fine Coarse Loop C3 C4 Ratio

/-- The physical base Mayer factor precedes its short/raw
presentation. Distinct boolean representations of a single C
path are NOT distinct optional labels in product (1+h). -/
def ExplicitGaugeOptionalTicket.base
    {D R M H P F C L2 L3 L4 G:Type}:
    ExplicitGaugeOptionalTicket D R M H P F C L2 L3 L4 G→
    ExplicitGaugeOptionalTicket D R M H P F C L2 L3 L4 G
  | .loopC2 p _=>.loopC2 p false
  | .classicalC3 p _=>.classicalC3 p false
  | .classicalC4 p _=>.classicalC4 p false
  | p=>p

theorem ExplicitGaugeOptionalTicket.base_idem
    {D R M H P F C L2 L3 L4 G:Type}
    (p:ExplicitGaugeOptionalTicket D R M H P F C L2 L3 L4 G):
    p.base.base=p.base:=by cases p <;> rfl

/-- Actual complete chosen optional roster is a subset of
original distinct BASE labels; resolving a true short/raw
presentation cannot duplicate a physical factor. Construct its
ticket embedding from the actual selected base roster and the
one original branch presentation on each base. -/
def explicitOptionalTicketFromBaseJan02
    {D R M H P F C L2 L3 L4 G:Type}
    {Q:Type}(base:Q↪ExplicitGaugeOptionalTicket D R M H P F C L2 L3 L4 G)
    (choose:Q→ExplicitGaugeOptionalTicket D R M H P F C L2 L3 L4 G)
    (h:∀q,(choose q).base=base q):
    Q↪ExplicitGaugeOptionalTicket D R M H P F C L2 L3 L4 G:=
  ⟨choose,fun a b he=>base.injective ((h a).symm.trans
    ((congrArg ExplicitGaugeOptionalTicket.base he).trans (h b)))⟩

theorem explicitOptionalTicketFromBaseUniqueJan02
    {D R M H P F C L2 L3 L4 G:Type}
    {Q:Type}(base:Q↪ExplicitGaugeOptionalTicket D R M H P F C L2 L3 L4 G)
    (choose:Q→ExplicitGaugeOptionalTicket D R M H P F C L2 L3 L4 G)
    (h:∀q,(choose q).base=base q):
    Function.Injective (fun q=>(explicitOptionalTicketFromBaseJan02 base choose h q).base):=by
  intro a b he
  exact base.injective ((h a).symm.trans (he.trans (h b)))

local notation "Ticket" => ExplicitGaugeOptionalTicket
  (actualOldOptionalDefaultRoster432 OG) Rraw Rmean Dkeep Rhaar
  (H×F×QF) (H×Cc×QC) K2 K3 K4 γ
variable (stages:{ls:List ActualOldLoopStage432//ls.map ActualOldLoopStage432.classical=S.before})
variable (hardPr:Pr→(Used→ℝ)→ℝ)
variable (outRaw:(Used→ℝ)→Rraw→ℝ)(outMean:(Used→ℝ)→Rmean→ℝ)
variable (outDet:(Used→ℝ)→Link N.val→ℝ)
variable (outHaar:Link N.val→(Used→ℝ)→ℝ)
variable (hardTail:H×F×QF→(Used→ℝ)→ℝ)
variable (good2:K2→(Used→ℝ)→Bool)(hard2 out2:K2→(Used→ℝ)→ℝ)
variable (good3:K3→(Used→ℝ)→Bool)(hard3 out3:K3→(Used→ℝ)→ℝ)
variable (good4:K4→(Used→ℝ)→Bool)(hard4 out4:K4→(Used→ℝ)→ℝ)

local notation "Dg" z => fun h=>(actualOldReverseHeldMovingInput432 A
  C.gaugeHs C.gaugeStep C.row v V C.cutC
  (fun z e=>actualOldAnalyticMinQ432 G (A.rawNative z) e) cut z h).eval
local notation "Hs" => actualOldDiagonalHistory432 C.gaugeHs
local notation "Ff" => restrictActualRealMomentum (actualEllSymbol Hs C.row.σfine C.row.cdfine C.row.fineRoot)
local notation "Fc" => restrictActualRealMomentum
  (actualEllSymbol (actualOrdinaryPoleStep Hs C.gaugeStep) C.row.σout C.row.cdout C.row.outRoot)

/-- Original C2/C3/C4 records generated by same prior classical
chronology and actual ideal loop slices. -/
def explicitLoopRecord (k:K2) : ActualOldLoopC2Record432 N :=
  actualOldLoopPriorFromLifted432
    (actualOldWilsonLoopChronological432 S.topRow S.topMeshes stages.val).loop k
def explicitC3Record (k:K3) : ActualOrdinaryClassicalC3Record N :=
  actualFlagshipBareRectWilsonPrior3_432 S.topRow S.topMeshes S.before k
def explicitC4Record (k:K4) : ActualOrdinaryClassicalC4Record N :=
  actualFlagshipBareRectWilsonPrior4_432 S.topRow S.topMeshes S.before k

/-- Zero-safe raw versus protected short exponent; no beta for loop C2. -/
def selectedScalarExponent (short good:Bool)(hard outer:ℝ)(pref value:ℂ) : ℂ :=
  if short then if outer=0 then 0 else -pref*(outer:ℂ)*value
  else if good then -pref*(hard:ℂ)*value else 0

/-- Actual optional numerical ticket: one exact original Mayer for each
exponent; default and ratio already are their original Mayer forms
and must not be exponentiated again. Original branch Boolean decides
short vs raw C2/C3/C4, not two simultaneous factors. Grade separation
for these exact exponents is a separate analytic price obligation. -/
def explicitCurrentOptionalValue (z:Used→ℝ)(p:Ticket) : ℂ :=
  match p with
  | .default q=>actualOldOptionalDefaultValue432 OG OV hardPr q z
  | .rawShort q=>
    if outRaw z q=0 then 0 else
      Complex.exp (actualOldShortAnalyticGroupedExponent432 (Dg z) OG.w OG.selected (OV.cur z)
        β (outRaw z q) q.val.1 q.val.2)-1
  | .meanShort q=>
    if outMean z q=0 then 0 else
      Complex.exp (actualOldShortAnalyticMeanExponent432 OG.selected (OV.mean z)
        β (outMean z q) q.val.1 q.val.2)-1
  | .determinant q=>
    let F:=actualFirstPhysicalDeterminantNegativeLog432 Gram Flat Win Win q.val
    let e:=match q.val with
      | .localPair e=>if outDet z e=0 then 0 else -(outDet z e:ℂ)*(F:ℂ)
      | _=>-(F:ℂ)
    Complex.exp e-1
  | .haar q=>Complex.exp (actualOldOneUsedOptionalHaarExponent432 A
      C.gaugeStep.L sites r Tree outHaar q z)-1
  | .fineTail q=>
    if hardTail q z=0 then 0 else
      Complex.exp (-β*(1/384:ℂ)*(hardTail q z:ℂ)*
        (actualOldNativeEllPair432 Ff
          (actualOldOrdinarySignedNativeField432 N C.cutF (A.rawNative z) q.1)
          v.t v.rsel q.2.1 q.2.2.val.1 q.2.2.val.2:ℂ))-1
  | .coarseTail q=>Complex.exp (β*(1/384:ℂ)*
      (actualOldNativeEllPair432 Fc
        (actualOldOrdinarySignedNativeField432 M C.cutC V q.1)
        v.tc v.rsel q.2.1 q.2.2.val.1 q.2.2.val.2:ℂ))-1
  | .loopC2 q short=>Complex.exp (selectedScalarExponent short (good2 q z)
      (hard2 q z) (out2 q z) 1
      (actualOldLoopC2Value432 (explicitLoopRecord S stages q)
        (actualNativeFieldToPaper N C.cutF (A.rawNative z))))-1
  | .classicalC3 q short=>Complex.exp (selectedScalarExponent short (good3 q z)
      (hard3 q z) (out3 q z) β
      (actualOldPriorC3UnitValue432 (explicitC3Record S q)
        (actualNativeFieldToPaper N C.cutF (A.rawNative z))))-1
  | .classicalC4 q short=>Complex.exp (selectedScalarExponent short (good4 q z)
      (hard4 q z) (out4 q z) β
      (actualOldPriorC4UnitValue432 (explicitC4Record S q)
        (actualNativeFieldToPaper N C.cutF (A.rawNative z))))-1
  | .ratio q=>actualOldOneUsedRatioMayer432 A C.gaugeStep.L r lab hEnds β q z

end Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
end
