import B7ActualOldOneUsedOptionalConcreteTable432
import B7ActualOldReverseHeldTrueOwnerGeometryTotal432
import B7ActualOldChronologicalOneUsedStageTotal432
import ActualOldReverseHeldTaggedGeneratedOwnerNumerics432
import B7ActualOldAnalyticPairedRawEnergy432
import B7ActualOldChronologicalOneUsedOptionalShortEnergyTotal432
import B7ActualOldChronologicalOneUsedOptionalDetTotal432
import B7ActualOldOneUsedOptionalHaar432
import B7ActualOldOptionalDefaultOutsideB432
import B7ActualOldChronologicalOneUsedEllTailTotal432
import B7ActualOldChronologicalOneUsedClassicalTotal432
import B7ActualOldChronologicalOneUsedLoopC2Total432
import B7ActualOldOneUsedRatio432
import B7ActualOldCurrentGaugeCorePhysicalReads432
import B7ActualOldRHSXiPhysicalReadAttachment432
import B7ActualOldRatioNestedGramRead432

/-! Concrete current optional same-chart numerical read dispatcher on the actual original Ticket. Complete original per-key guard and physical row transport registrations remain explicit. No inferred reads from numerical zeros or generic full-bank query. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualRepairReferenceCell851
open scoped BigOperators
variable {N M:ℕ+}{Read J I Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C" => S.source.measured.template.common
local notation "Tree" => actualOldMeasuredPhysicalTree432 S
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "w0" => actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r Tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)

variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Used" => actualOldChronologicalComponentUsed432 S sites r Sraw Zreads
local notation "A" => actualOldChronologicalOneUsedChartTotal432 S V T v cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy

open XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualOldReversePhysicalOwnerGeometryValues432
open scoped Matrix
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

variable (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
variable (covered:Site N.val→Bool)

local notation "OG" =>
  actualOldReverseHeldTrueOwnerGeometryTotal432 T C.gaugeHs C.row v C.cutC cut sites r Tree
    anchorsTag covered

variable (j0:ℝ)(β:ℂ)(Aflat:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable (bad:(Used→ℝ)→Site N.val→Bool)(rlink:(Used→ℝ)→Link N.val→ℝ)

/-- SAME A already used in old measured occupied B. One complete
true raw tag tuple gives the current moving physical rows and
H1 likelihood on the exact SAME standardized coordinates.
No independent row values/covariance/mean likelihood. -/
local notation "OV" =>
  actualOldReverseHeldWeightedOwnerValues432 A Moving j0 β Aflat C.gaugeStep.L r
    χ rho δ W cchart Sf Sn covered bad (actualActiveLink sites C.gaugeStep.L r Tree) rlink
    C.gaugeStep.J (fun (_:Unit)=>rawSiteOK432 G)
    (fun (_:Unit)=>rawSiteEligible432 G) (fun (_:Unit)=>rawBondOK432 G)
    decode (fun _=>()) a b


open XuGap.NativeSchwartz XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalFlatSymbolEntry851

local notation "F"=>RegisteredFace N.val
local notation "B"=>RegisteredBond M.val
local notation "Cc"=>RegisteredFace M.val
local notation "K"=>RegisteredComplement M.val
local notation "H"=>ActualFirstSignedChannel432
local notation "Pr"=>ActualOldOwnerProfileKey432 F B N.val
local notation "Rraw"=>actualOldAnalyticOptionalRawRoster432 sites r OG.fine OG.noise OG.coarse OG.compl
local notation "Rmean"=>actualOldAnalyticOptionalMeanRoster432 OG.selected sites r OG.fine OG.noise
local notation "Dlabel"=>ActualFirstPhysicalDeterminantLabel432 (Link N.val)
local notation "Dkeep"=>{p:Dlabel//actualOldOptionalDetEligibleTotal432 S sites r p}
local notation "Rhaar"=>actualOldOptionalHaarRoster432 (N:=N) (M:=M) C.gaugeStep.L sites r Tree
local notation "QF"=>{q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
  actualOldNativeEllTail432 cut q.1 q.2}
local notation "QC"=>{q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
  actualOldNativeEllTail432 (cut/C.gaugeStep.L) q.1 q.2}
local notation "K2"=>ActualOldLoopC2CoverKey432 N×ActualStationaryHChannel
local notation "K3"=>ActualClassicalC3CoverKey432 N×ActualStationaryHChannel
local notation "K4"=>ActualClassicalC4CoverKey432 N×ActualStationaryHChannel
variable {γ:Type}[Fintype γ]
variable (lab:γ↪RatioLabel (Link N.val×Fin 3) Act)
variable (hEnds:∀k i,i∈ratioEndpoints (lab k)→i∈Used)
variable (stages:{ls:List ActualOldLoopStage432//ls.map ActualOldLoopStage432.classical=S.source.before})

/-- The true actual selected structural ticket variants.
The C branch Bool is original remoteness decision (true=short);
it is not a second independently selectable copy of its key.
The source roster must contain exactly the original chosen
alternatives, not each constructor for every possible key. -/
local notation "Ticket"=>ActualOldCurrentGaugeOptionalTicket432
  (actualOldOptionalDefaultRoster432 OG) Rraw Rmean Dkeep Rhaar
  (H×F×QF) (H×Cc×QC) K2 K3 K4 γ


open XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualRatioEndpointEnvelope851
open XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.Sprint19
local notation "Col"=>Link N.val×Fin 3

/-- The exact structural distinction of physical raw links,
held RAW coarse links, matrix-column indices and explicit
standardized Gaussian endpoints. Additional original tests
retain their own site/tag/selection metadata. -/
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val Act
variable (pot:H→Cc→Finset B)
local notation "R0"=>Moving 0 actualFirstIdentityChannel432

local notation "DefaultPacket"=>fun (p:Pr)=>
  let E:=actualOldCurrentDefaultCoordinateLink432 (F:=F)(B:=B) p
  { raw:=actualOldCurrentDefaultRawReads432 G R0 p
    held:=actualOldCurrentDefaultCoarseReads432 R0 p
    columns:=E.product Finset.univ
    z:=actualOldCurrentPhysicalCoordinateUsed432 A.w E
    siteTags:=actualOldCurrentDefaultSiteTags432 R0 p
    bondTags:=actualOldCurrentDefaultBondTags432 R0 p :Packet}

/-- Current analytic Q numeric reads: structural row's
possible M_n inputs in signed chart, then one exact
same signed stored positive coarse-link decoder to actual
original physical min-Q source. No raw axial fallback. -/
local notation "SignedMinQ"=>fun (h:H)(p:RawRow F B Cc K)=>
  (actualOldAnalyticRawPredictorReads432 (pot h) p).biUnion fun b=>
    actualOldMinQNumericalReads432 G
      (actualOldOrdinarySignedNativeStored432 C.cutC h ((Moving 0 h).bond b))

/-- Remaining actual original numerical row/path closure.
Literal fixed selected structure of the same old raw rows
and affine mean from actual Author six/affine packet: true
copied transports and normalized qbar, held V, actual frozen
UF and original selected current/mean coordinates. --/
local notation "affineCurrent"=>fun (h:H)(a:InputRow F B)=>
  actualOldAffinePacketCurrent432 T A.w
    (actualOldAffineCurrentRowRead432 T C.cutC cut sites r Tree v.tc v.rsel (h,a))
local notation "affineMean"=>fun (h:H)(a:InputRow F B)=>
  actualOldAffinePacketCurrent432 T A.w
    (actualOldAffineMeanRowRead432 T C.cutC cut sites r Tree v.tc v.rsel (h,a))
local notation "RawEnergyCore"=>fun (h:H)(p:RawRow F B Cc K)(analytic:Bool)=>
  actualOldCurrentRawEnergyStructuralPacket432 (I:=Act) C.gaugeStep C.cutF C.cutC G
    cut v.t v.tc v.rsel h analytic p
/-- Grouped short raw row with exactly its own actual selected
affine negative terms BEFORE Mayer. True fixed selected masks
are structural; all their negative tests retained by extra. -/
local notation "ShortRawSource"=>fun (p:Rraw)=>
  let h:=p.val.1
  let raw:=p.val.2
  let P:=RawEnergyCore h raw true
  match raw with
  | .inl q=>
    ((Finset.univ:Finset (Fin 2×Fin 3)).filter fun ic=>
      OG.selected h (.inl (q,ic.1,ic.2))=true).toList.foldl
        (fun acc ic=>actualOldCurrentReadPacketUnion432 acc (affineCurrent h (.inl (q,ic.1,ic.2)))) P
  | .inr (.inl b)=>
    ((Finset.univ:Finset (Fin 3)).filter fun c=>OG.selected h (.inr (b,c))=true).toList.foldl
      (fun acc c=>actualOldCurrentReadPacketUnion432 acc (affineCurrent h (.inr (b,c)))) P
  | .inr (.inr _)=>P
local notation "MeanSource"=>fun (p:Rmean)=>affineMean p.val.1 p.val.2
local notation "columnSource"=>actualOldAffinePaddedColumnFullCurrent432 T cut sites r Tree C.cutC A.w v.tc v.rsel
variable (extra:Ticket→Packet)

local notation "CoreReads"=>fun (p:Ticket)=>match p with
  | .default p=>DefaultPacket p.val
  | .rawShort p=>actualOldCurrentReadPacketUnion432 (ShortRawSource p)
      {raw:=SignedMinQ p.val.1 p.val.2}
  | .meanShort p=>MeanSource p
  | .determinant p=>
    {columns:=match p.val with
      | .localPair e=>(actualFirstPhysicalDeterminantReads432 (.localPair e)).toFinset
      | .windowTail ref i x k ww=>if ref then ∅ else
          (actualFirstPhysicalDeterminantReads432 (.windowTail ref i x k ww)).toFinset
      | .covarianceTail i k ww=>actualOldDetCovarianceNestedColumns432 T cut sites r Tree i k ww}
  | .haar p=>{columns:=({p.val}:Finset (Link N.val)).product Finset.univ,
      z:=actualOldCurrentPhysicalCoordinateUsed432 A.w {p.val}}
  | .fineTail p=>{raw:=actualOldChronologicalFineTailReadTotal432 S v cut p.1 p.2.1 p.2.2}
  | .coarseTail p=>{held:=actualOldChronologicalCoarseTailReadTotal432 S v cut p.1 p.2.1 p.2.2}
  | .loopC2 p _=>{raw:=((actualOldChronologicalPriorLoopReads432 S stages p).map
      (fun e=>((siteEquiv N C.cutF).symm e.1,e.2))).toFinset}
  | .classicalC3 p _=>{raw:=((actualOldChronologicalPriorC3ReadsTotal432 S p).map
      (fun e=>((siteEquiv N C.cutF).symm e.1,e.2))).toFinset}
  | .classicalC4 p _=>{raw:=((actualOldChronologicalPriorC4ReadsTotal432 S p).map
      (fun e=>((siteEquiv N C.cutF).symm e.1,e.2))).toFinset}
  | .ratio p=>{columns:=actualOldRatioFullNestedColumns432 T cut sites r Tree A.w.loc (lab p),
      z:=(ratioEndpoints (lab p)).toFinset}

/-- The actual column occurrence roster is extended by each
true COMPLETE physical current row/window-source dependency before
the component graph. Each columnSource is the full original
window/row closure, not just immediate neighbors; any recursively
needed physical columns/read endpoints are already included.
Include all possible profile and negative checks from original
extra; no numerical filtering. -/
def actualOldCurrentOptionalFullReadPacketFromSixNested432(p:Ticket):Packet:=
  let P:=actualOldCurrentReadPacketUnion432 (extra p) (CoreReads p)
  let C0:=P.columns.toList.foldl (fun acc c=>actualOldCurrentReadPacketUnion432 acc (columnSource c)) P
  -- Flat empty-seed geometry is attached AFTER current matrix
  -- reads: it never manufactures a current frozen UF value.
  match p with
  | .determinant q=>actualOldCurrentReadPacketUnion432 C0
      {columns:=actualOldDetFlatStructuralColumns432 T cut r q.val}
  | _=>C0

/-- Direct base metadata for one true selected current gauge
key before pAllowed: raw and coarse raw guards are distinct;
matrix/explicit-Z coordinates retain original physical window
positions and true coarse tag endpoints. Neither this nor
its column-source union asserts missing actual source prices. -/
open XuGap.ActualOrdinaryProjectedComponentWindow851
def actualOldCurrentReadPacketDecorateFromSixNested432
    (P:Packet)(D:ActualOrdinaryDecoratedRead N.val M.val):
    ActualOrdinaryDecoratedRead N.val M.val:=
  {D with
    base:=D.base∪actualOldPhysicalLinkEndpoints432 P.raw,
    windowReads:=D.windowReads∪P.columns.image (fun c=>c.1.1)∪
      ((actualOldComponentCoordinates432 A.w P.raw P.z).biUnion A.w.patch).image (fun c=>c.1.1),
    outputSupport:=D.outputSupport∪
      ((actualOldPhysicalLinkEndpoints432 P.held∪P.siteTags∪
        actualOldPhysicalLinkEndpoints432 P.bondTags).image toNativeSite)}

section Mandatory
open XuGap.ActualGeneratedMandatorySplit851 XuGap.ActualSelectedEnergyRoster851
  XuGap.ActualEnergyOccurrence851 XuGap.ActualGeneratedOwnerModulus851
local notation "Live"=>LiveEnergy (F:=F)(B:=B)(C:=Cc)(K:=K) OG.selected
local notation "Tag"=>ActualOldReverseLikelihoodKey432 M.val
local notation "Mand"=>PhysicalMandatory (F:=F)(B:=B)(C:=Cc)(K0:=K)
  (De:=Link N.val)(Tag:=Tag)(Pr:=Pr) OG.selected
local notation "Own"=>originalFullSeedComponent851 sites r
variable (mandatoryExtra:Mand→Packet)
local notation "LiveEnergyPacket"=>fun (e:Live)=>match e.val.2 with
  | .inl p=>RawEnergyCore e.val.1 p false
  | .inr (.inl a)=>affineCurrent e.val.1 a
  | .inr (.inr a)=>affineMean e.val.1 a

/-- Genuine full possible moving raw Q inputs on an actual
mandatory raw energy occurrence. Unlike optional analytic
short raw rows, this uses the original tagged Q(U) branch.
Transport each signed input bond to actual positive stored
coarse key before the same G predicate/connector reads. -/
local notation "MandatoryQ"=>fun (h:H)(p:RawRow F B Cc K)=>
  ((actualOldAnalyticRawPredictorReads432 (pot h) p).image fun b=>
    actualOldOrdinarySignedNativeStored432 C.cutC h ((Moving 0 h).bond b))

local notation "MandatoryEnergyCore"=>fun (l:Live)=>match l.val.2 with
  | .inl p=>
    let Qs:=MandatoryQ l.val.1 p
    actualOldCurrentReadPacketUnion432 (LiveEnergyPacket l)
      {raw:=Qs.biUnion (rawBondCompleteReads432 G),
       siteTags:=actualOldPhysicalLinkEndpoints432 Qs,
       bondTags:=Qs}
  | .inr _=>LiveEnergyPacket l

local notation "TagPacket"=>fun (q:Tag)=>
  let x:=actualOldLikelihoodStoredSite432 q.1
  match q.2 with
  | none=>({raw:=rawLikelihoodCompleteReads432 G q,siteTags:={x}}:Packet)
  | some j=>{raw:=rawLikelihoodCompleteReads432 G q,siteTags:={x,advance x j},bondTags:={(x,j)}}

local notation "MandatoryCore"=>fun (l:Mand)=>match l with
  | .inl e=>MandatoryEnergyCore e
  | .inr (.inl e)=>{columns:=(actualFirstPhysicalDeterminantReads432 (.localPair e)).toFinset}
  | .inr (.inr (.inl q))=>TagPacket q
  | .inr (.inr (.inr p))=>DefaultPacket p

local notation "FullMandatory"=>fun l=>
  let P:=actualOldCurrentReadPacketUnion432 (mandatoryExtra l) (MandatoryCore l)
  let C0:=P.columns.toList.foldl (fun acc c=>actualOldCurrentReadPacketUnion432 acc (columnSource c)) P
  match l with
  | .inr (.inl e)=>actualOldCurrentReadPacketUnion432 C0
      {columns:=actualOldDetFlatStructuralColumns432 T cut r (.localPair e)}
  | _=>C0

/-- Exact owner-local mandatory set, not all global seed
owners. Whole B ticket carries every current required query
and the assigned frozen roster exactly once, matching the
same actual numerical local owner product. -/
def actualOldCurrentMandatoryOwnerReadPacketFromSixNested432(o:Own):Packet:=
  let qs:=originalFullMandatoryQueries851 OG.sites OG.r OG.kind OG.anchors o
  let fs:=originalFullFrozenFor851 OG.sites OG.r OG.frozen OG.fsite o
  qs.toList.foldl (fun acc q=>actualOldCurrentReadPacketUnion432 acc (FullMandatory q))
    {raw:=fs}

end Mandatory
end Step17Source.Occupied.Marked
