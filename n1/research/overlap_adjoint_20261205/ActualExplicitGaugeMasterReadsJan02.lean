import ActualFreshCCanonicalSupportJan02
import ActualRatioPhysicalColorSaturationJan02
import ActualExplicitGaugeOwnerOptionalJan02
import ActualExplicitGaugeChartWithCopyQJan02
import ActualExplicitGaugeSixNestedReadsJan02
import ActualOldReverseHeldTaggedGeneratedOwnerNumerics432
import B7ActualOldAnalyticPairedRawEnergy432
import B7ActualOldOneUsedOptionalHaar432
import B7ActualOldOptionalDefaultOutsideB432
import B7ActualOldOneUsedRatio432
import B7ActualOldCurrentGaugeCorePhysicalReads432
import B7ActualOldRHSXiPhysicalReadAttachment432
import B7ActualOldRatioNestedGramRead432

/-! Literal pre-Used gauge read dispatcher for the actual global
branch table. The same eleven tickets and mandatory owner
queries as the previous six-nested source. The only changes
are use of original actual native windows directly, and use
of the registered copied row's geometry: registeredOrdinaryInput
has fx=Prod.fst, axes=orderedFaceAxis, bond=id independently of
any numerical U,Ubar,W,Q. No held chart, Used, raw coordinate
zero evaluation, or density appears in this structural source.
Fresh C3/C4 raw numerical support is the literal complete based record
geometry before fit; unavailable historical ReadList aliases are not
identified or used. Source-only native. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open Step17Source.Occupied.ExplicitRawC234Jan02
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

variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C" => S.template.common
local notation "Tree" => S.tree
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)
variable (Qcopy:Config M.val)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "w0" => actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r Tree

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
local notation "Ref" => actualExplicitCopiedInputQJan02 S.template V v cut Qcopy

variable (anchorsTag:ActualOldReverseLikelihoodKey432 M.val→Finset (NativeSite M.val))
variable (covered:Site N.val→Bool)

local notation "OG" =>
  explicitOwnerGeometry S V T v Qcopy cut sites r anchorsTag covered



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
local notation "Dkeep"=>{p:Dlabel//explicitDetEligible S sites r p}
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
variable (stages:{ls:List ActualOldLoopStage432//ls.map ActualOldLoopStage432.classical=S.before})

/-- The true actual selected structural ticket variants.
The C branch Bool is original remoteness decision (true=short);
it is not a second independently selectable copy of its key.
The source roster must contain exactly the original chosen
alternatives, not each constructor for every possible key. -/
local notation "Ticket"=>ExplicitGaugeOptionalTicket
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
local notation "R0"=>Ref actualFirstIdentityChannel432

local notation "DefaultPacket"=>fun (p:Pr)=>
  let E:=actualOldCurrentDefaultCoordinateLink432 (F:=F)(B:=B) p
  { raw:=actualOldCurrentDefaultRawReads432 G R0 p
    held:=actualOldCurrentDefaultCoarseReads432 R0 p
    columns:=E.product Finset.univ
    z:=actualOldCurrentPhysicalCoordinateUsed432 w0 E
    siteTags:=actualOldCurrentDefaultSiteTags432 R0 p
    bondTags:=actualOldCurrentDefaultBondTags432 R0 p :Packet}

/-- Current analytic Q numeric reads: structural row's
possible M_n inputs in signed chart, then one exact
same signed stored positive coarse-link decoder to actual
original physical min-Q source. No raw axial fallback. -/
local notation "SignedMinQ"=>fun (h:H)(p:RawRow F B Cc K)=>
  (actualOldAnalyticRawPredictorReads432 (pot h) p).biUnion fun b=>
    actualOldMinQNumericalReads432 G
      (actualOldOrdinarySignedNativeStored432 C.cutC h ((Ref h).bond b))

/-- Remaining actual original numerical row/path closure.
Literal fixed selected structure of the same old raw rows
and affine mean from actual Author six/affine packet: true
copied transports and normalized qbar, held V, actual frozen
UF and original selected current/mean coordinates. --/
local notation "affineCurrent"=>fun (h:H)(a:InputRow F B)=>
  actualOldAffinePacketCurrent432 T w0
    (actualOldAffineCurrentRowRead432 T C.cutC cut sites r Tree v.tc v.rsel (h,a))
local notation "affineMean"=>fun (h:H)(a:InputRow F B)=>
  actualOldAffinePacketCurrent432 T w0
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
local notation "columnSource"=>actualOldAffinePaddedColumnFullCurrent432 T cut sites r Tree C.cutC w0 v.tc v.rsel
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
      z:=actualOldCurrentPhysicalCoordinateUsed432 w0 {p.val}}
  | .fineTail p=>{raw:=(actualOldNativeEllPairRead432 v.t v.rsel p.2.1 p.2.2.val.1 p.2.2.val.2).image
      (actualOldOrdinarySignedNativeStored432 C.cutF p.1)}
  | .coarseTail p=>{held:=(actualOldNativeEllPairRead432 v.tc v.rsel p.2.1 p.2.2.val.1 p.2.2.val.2).image
      (actualOldOrdinarySignedNativeStored432 C.cutC p.1)}
  | .loopC2 p _=>{raw:=((actualOldLoopC2Reads432 (explicitLoopRecord S stages p)).map
      (fun e=>((siteEquiv N C.cutF).symm e.1,e.2))).toFinset}
  | .classicalC3 p _=>{raw:=actualFreshCNumerical C.cutF (actualFreshC3Geometry (explicitC3Record S p))}
  | .classicalC4 p _=>{raw:=actualFreshCNumerical C.cutF (actualFreshC4Geometry (explicitC4Record S p))}
  | .ratio p=>{columns:=actualOldRatioFullNestedColumns432 T cut sites r Tree w0.loc (lab p),
      z:=(ratioEndpoints (lab p)).toFinset}

/-- The actual column occurrence roster is extended by each
true COMPLETE physical current row/window-source dependency before
the component graph. Each columnSource is the full original
window/row closure, not just immediate neighbors; any recursively
needed physical columns/read endpoints are already included.
Include all possible profile and negative checks from original
extra; no numerical filtering. -/
def actualExplicitMasterOptionalReadPacketJan02(p:Ticket):Packet:=
  let P:=actualOldCurrentReadPacketUnion432 (extra p) (CoreReads p)
  let C0:=P.columns.toList.foldl (fun acc c=>actualOldCurrentReadPacketUnion432 acc (columnSource c)) P
  -- Flat empty-seed geometry is attached AFTER current matrix
  -- reads: it never manufactures a current frozen UF value.
  match p with
  | .determinant q=>actualOldCurrentReadPacketUnion432 C0
      {columns:=actualOldDetFlatStructuralColumns432 T cut r q.val}
  | _=>C0

/-- Numeric profile packet: the actual complete original
raw/held/column read closure is retained. Its explicit a
coordinates originate only in the literal numeric CoreReads.
Column/mean/Gram closure can read source fields but must not
manufacture extra numerical standardized displacement args. -/
def actualExplicitMasterOptionalNumericPacketJan02(p:Ticket):Packet:=
  let P:=actualExplicitMasterOptionalReadPacketJan02
    (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
    (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
    (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot)
    (extra:=fun _=>{}) p
  {P with z:=(CoreReads p).z}

/-- Exact union closure preserves the original explicit Z endpoints,
including a ratio endpoint not in any raw link read. -/
theorem actualExplicitPacketFoldZContainsJan02
    (P:Packet)(cs:List (Link N.val×Fin 3)):
    P.z⊆(cs.foldl (fun acc c=>actualOldCurrentReadPacketUnion432 acc (columnSource c)) P).z:=by
  induction cs generalizing P with
  | nil=>exact Finset.Subset.rfl
  | cons c cs ih=>
    exact (show P.z⊆(actualOldCurrentReadPacketUnion432 P (columnSource c)).z from
      Finset.subset_union_left).trans (ih _)

theorem actualExplicitPacketFoldRawContainsJan02
    (P:Packet)(cs:List (Link N.val×Fin 3)):
    P.raw⊆(cs.foldl (fun acc c=>actualOldCurrentReadPacketUnion432 acc (columnSource c)) P).raw:=by
  induction cs generalizing P with
  | nil=>exact Finset.Subset.rfl
  | cons c cs ih=>
    exact (show P.raw⊆(actualOldCurrentReadPacketUnion432 P (columnSource c)).raw from
      Finset.subset_union_left).trans (ih _)

def actualExplicitMasterDefaultCoreJan02(p:Pr):Packet:=DefaultPacket p

theorem actualExplicitMasterDefaultCoreContainsJan02(p:actualOldOptionalDefaultRoster432 OG):
    (actualExplicitMasterDefaultCoreJan02 p.val).raw⊆
      (actualExplicitMasterOptionalReadPacketJan02
        (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
        (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
        (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot)(extra:=extra) (.default p)).raw∧
    (actualExplicitMasterDefaultCoreJan02 p.val).z⊆
      (actualExplicitMasterOptionalReadPacketJan02
        (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
        (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
        (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot)(extra:=extra) (.default p)).z:=by
  unfold actualExplicitMasterOptionalReadPacketJan02 actualExplicitMasterDefaultCoreJan02
  dsimp only
  exact ⟨Finset.subset_union_right.trans (actualExplicitPacketFoldRawContainsJan02 _ _),
    Finset.subset_union_right.trans (actualExplicitPacketFoldZContainsJan02 _ _)⟩

theorem actualExplicitMasterHaarCoreZContainsJan02(p:Rhaar):
    actualOldCurrentPhysicalCoordinateUsed432 w0 {p.val}⊆
      (actualExplicitMasterOptionalReadPacketJan02
        (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
        (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
        (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot)
        (extra:=extra) (.haar p)).z:=by
  unfold actualExplicitMasterOptionalReadPacketJan02
  dsimp only
  exact Finset.subset_union_right.trans (actualExplicitPacketFoldZContainsJan02 _ _)

theorem actualExplicitMasterRatioPacketEndsJan02(g:γ):
    (ratioEndpoints (lab g)).toFinset⊆
      (actualExplicitMasterOptionalReadPacketJan02 (S:=S)(V:=V)(T:=T)(v:=v)
        (Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)(axialDecode:=axialDecode)
        (member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
        (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot)
        (extra:=extra) (.ratio g)).z:=by
  unfold actualExplicitMasterOptionalReadPacketJan02
  dsimp only
  exact Finset.subset_union_right.trans (actualExplicitPacketFoldZContainsJan02 _ _)

/-- Direct base metadata for one true selected current gauge
key before pAllowed: raw and coarse raw guards are distinct;
matrix/explicit-Z coordinates retain original physical window
positions and true coarse tag endpoints. Neither this nor
its column-source union asserts missing actual source prices. -/
open XuGap.ActualOrdinaryProjectedComponentWindow851
def actualExplicitMasterReadPacketDecorateJan02
    (P:Packet)(D:ActualOrdinaryDecoratedRead N.val M.val):
    ActualOrdinaryDecoratedRead N.val M.val:=
  {D with
    base:=D.base∪actualOldPhysicalLinkEndpoints432 P.raw,
    windowReads:=D.windowReads∪P.columns.image (fun c=>c.1.1)∪
      ((actualOldComponentCoordinates432 w0 P.raw P.z).biUnion w0.patch).image (fun c=>c.1.1),
    outputSupport:=D.outputSupport∪
      ((actualOldPhysicalLinkEndpoints432 P.held∪P.siteTags∪
        actualOldPhysicalLinkEndpoints432 P.bondTags).image toNativeSite)}

section GlobalOptional
variable {Optional:Type}[DecidableEq Optional]
variable (O:Finset Optional)
/-- Decode every genuinely selected global O key, not only those
in a pre-role Γ. Original alternative/base exclusion must be part
of the global chosen O source; no arbitrary extra ticket or
duplicated physical base is inserted by this read decoder. -/
variable (globalTicket:O→Ticket)
def actualExplicitMasterGlobalDefaultKeysJan02:Finset Optional:=by
  classical
  exact O.filter (fun q=>∃hq:q∈O,∃p,globalTicket ⟨q,hq⟩=.default p)
local notation "RareDefault"=>actualExplicitMasterGlobalDefaultKeysJan02
  (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
  (anchorsTag:=anchorsTag)(covered:=covered) (O:=O) globalTicket
variable (defaultArgs:RareDefault→List (Link N.val))
def actualExplicitMasterGlobalDefaultReadJan02(q:RareDefault):Packet:=
  let es:Finset (Link N.val):=(defaultArgs q).toFinset
  let js:=actualOldCurrentPhysicalCoordinateUsed432 w0 es
  let cols:=es.product Finset.univ
  cols.toList.foldl (fun acc k=>actualOldCurrentReadPacketUnion432 acc
    (actualOldAffineColumnFullCurrent432 T C.cutC cut sites r Tree v.tc v.rsel w0 k))
    {columns:=cols,z:=js}

def actualExplicitMasterGlobalOptionalPacketJan02(q:Optional):Packet:=by
  classical
  exact if h:q∈O then
    let P:=actualExplicitMasterOptionalReadPacketJan02
      (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
      (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
      (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot)(extra:=extra)
      (globalTicket ⟨q,h⟩)
    if hq:q∈RareDefault then actualOldCurrentReadPacketUnion432 P
      (actualExplicitMasterGlobalDefaultReadJan02
        (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
        (anchorsTag:=anchorsTag)(covered:=covered)(O:=O)(globalTicket:=globalTicket)
        defaultArgs ⟨q,hq⟩)
    else match globalTicket ⟨q,h⟩ with
      | .ratio _=>{P with z:=actualRatioEndpointColorClosureJan02 w0.loc P.z}
      | _=>P
  else {}
/-- Actual selected default prefix reads the complete original
ordered argument list's physical coordinates before any
individual representative is selected for evaluation. -/
theorem actualExplicitMasterGlobalDefaultZContainsJan02(q:RareDefault)(i:Act)
    (hi:(w0.loc i).1∈defaultArgs q):
    i∈(actualExplicitMasterGlobalOptionalPacketJan02
      (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
      (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
      (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot)
      (extra:=extra)(O:=O)(globalTicket:=globalTicket) defaultArgs q.val).z:=by
  classical
  have hq0:q.val∈O:=(Finset.mem_filter.mp q.property).1
  unfold actualExplicitMasterGlobalOptionalPacketJan02
  rw [dif_pos hq0,dif_pos q.property]
  apply Finset.mem_union_right
  unfold actualExplicitMasterGlobalDefaultReadJan02
  let es:Finset (Link N.val):=(defaultArgs q).toFinset
  let cols:=es.product Finset.univ
  let P:Packet:={columns:=cols,z:=actualOldCurrentPhysicalCoordinateUsed432 w0 es}
  change i∈(cols.toList.foldl (fun acc k=>actualOldCurrentReadPacketUnion432 acc
    (actualOldAffineColumnFullCurrent432 T C.cutC cut sites r Tree v.tc v.rsel w0 k)) P).z
  have hP:i∈P.z:=(actualOldUsedCoordinates_mem432 w0 es i).mpr (List.mem_toFinset.mpr hi)
  have hfold:∀(Q:Packet)(l:List (Link N.val×Fin 3)),Q.z⊆
      (l.foldl (fun acc k=>actualOldCurrentReadPacketUnion432 acc
        (actualOldAffineColumnFullCurrent432 T C.cutC cut sites r Tree v.tc v.rsel w0 k)) Q).z:=by
    intro Q l
    induction l generalizing Q with
    | nil=>exact Finset.Subset.rfl
    | cons j l ih=>exact Finset.subset_union_left.trans (ih _)
  exact hfold P _ hP

theorem actualExplicitMasterGlobalRatioPacketEndsJan02
    (q:O)(g:γ)(h:globalTicket q=.ratio g):
    (ratioEndpoints (lab g)).toFinset⊆
      (actualExplicitMasterGlobalOptionalPacketJan02
        (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
        (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
        (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot)
        (extra:=extra)(O:=O)(globalTicket:=globalTicket) defaultArgs q.val).z:=by
  classical
  have hp:=actualExplicitMasterRatioPacketEndsJan02
    (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
    (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
    (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot)(extra:=extra) g
  unfold actualExplicitMasterGlobalOptionalPacketJan02
  rw [dif_pos q.property]
  have hq:(⟨q.val,q.property⟩:O)=q:=Subtype.ext rfl
  simp only [hq,h]
  split
  · exact hp.trans Finset.subset_union_left
  · intro i hi
    apply (actualRatioEndpointClosureMemJan02 w0.loc _ i).mpr
    exact ⟨i,hp hi,rfl⟩
end GlobalOptional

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
    actualOldOrdinarySignedNativeStored432 C.cutC h ((Ref h).bond b))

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

/-- Export the actual literal original per-query metadata packet
used by the owner fold. This is not a new factor or numerical
evaluation. It enables the exact union of physical read supports
over actual member seeds without multiplying a shared query. -/
def actualExplicitMasterMandatorySingleQueryPacketJan02(l:Mand):Packet:=FullMandatory l

/-- Exact owner-local mandatory set, not all global seed
owners. Whole B ticket carries every current required query
and the assigned frozen roster exactly once, matching the
same actual numerical local owner product. -/
def actualExplicitMasterMandatoryOwnerReadPacketJan02(o:Own):Packet:=
  let qs:=originalFullMandatoryQueries851 OG.sites OG.r OG.kind OG.anchors o
  let fs:=originalFullFrozenFor851 OG.sites OG.r OG.frozen OG.fsite o
  qs.toList.foldl (fun acc q=>actualOldCurrentReadPacketUnion432 acc (FullMandatory q))
    {raw:=fs}

/-- True selected physical chart uses the same original native
windows and gauge rows for ANY choice of the Used roster. The
registered row geometry is not a new sample. -/
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "A"=>actualExplicitGaugeChartWithCopyQJan02 S.template V T v cut sites r
  UF dchart cfrozen χfrozen Sraw Zreads unused y hy Qcopy

theorem actualExplicitMasterWindowSameJan02:A.w=w0:=rfl

theorem actualExplicitMasterRowsSameJan02:
    A.rows=actualExplicitSelectedRowsQJan02 S.template V T v cut sites r UF dchart cfrozen χfrozen Qcopy:=rfl

/-- The copied row is used solely for its geometry. The actual
moving raw Q, U, ell, likelihood and density are untouched. -/
theorem actualExplicitMasterMovingGeometrySameJan02(z:A.used→ℝ)(h:H):
  let X:=actualOldReverseHeldTaggedMovingInput432 G A a b hδ C.gaugeHs C.gaugeStep
      C.row v V C.cutC cut z h
  let R:=Ref h
  X.fx=R.fx ∧ X.fμ=R.fμ ∧ X.fν=R.fν ∧ X.bond=R.bond := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Literal original same-chart packet agrees with pre-Used
master source for each actual selected gauge ticket. Any
additional original negative-test packet is common by its
actual registered structural label. -/
/- Insert in ActualExplicitGaugeMasterReadsJan02, immediately after
actualExplicitMasterMandatoryOwnerReadPacketJan02 (same section
Mandatory, existing Packet/Mand/Own/Core/FullMandatory notation).
Source-only exact read inclusion, no new read/measure. -/

/-- The literal existing numeric query before its own-window closure. -/
def actualExplicitMasterMandatoryQueryCoreJan02(l:Mand):Packet:=MandatoryCore l

/-- The literal existing mandatory query after the original column
and flat determinant structural closure; no altered enumeration. -/
def actualExplicitMasterMandatoryQueryReadJan02(l:Mand):Packet:=FullMandatory l

theorem actualExplicitMandatoryPacketFoldContainsJan02
    {T:Type}(p:T→Packet)(ls:List T)(P:Packet):
    let O:=ls.foldl (fun acc q=>actualOldCurrentReadPacketUnion432 acc (p q)) P
    (P.raw⊆O.raw ∧ P.z⊆O.z ∧ P.held⊆O.held) ∧
    ∀q∈ls,(p q).raw⊆O.raw ∧ (p q).z⊆O.z ∧ (p q).held⊆O.held:=by
  induction ls generalizing P with
  | nil =>
    exact ⟨⟨Finset.Subset.rfl,Finset.Subset.rfl,Finset.Subset.rfl⟩,by simp⟩
  | cons j js ih =>
    dsimp only [List.foldl_cons]
    let P':=actualOldCurrentReadPacketUnion432 P (p j)
    have H:=ih P'
    refine ⟨⟨Finset.subset_union_left.trans H.1.1,
      Finset.subset_union_left.trans H.1.2.1,
      Finset.subset_union_left.trans H.1.2.2⟩,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with he|he
    · subst q
      exact ⟨Finset.subset_union_right.trans H.1.1,
        Finset.subset_union_right.trans H.1.2.1,
        Finset.subset_union_right.trans H.1.2.2⟩
    · exact H.2 q he

/-- Mandatory Core's true raw, z, held fields survive the actual
columns and flat determinant structural union. -/
theorem actualExplicitMasterMandatoryCoreInQueryJan02(l:Mand):
    (MandatoryCore l).raw⊆(FullMandatory l).raw ∧
    (MandatoryCore l).z⊆(FullMandatory l).z ∧
    (MandatoryCore l).held⊆(FullMandatory l).held:=by
  let P:=actualOldCurrentReadPacketUnion432 (mandatoryExtra l) (MandatoryCore l)
  let C0:=P.columns.toList.foldl (fun acc c=>actualOldCurrentReadPacketUnion432 acc (columnSource c)) P
  have H: (MandatoryCore l).raw⊆C0.raw ∧
      (MandatoryCore l).z⊆C0.z ∧ (MandatoryCore l).held⊆C0.held:=by
    have h:=(actualExplicitMandatoryPacketFoldContainsJan02 columnSource P.columns.toList P).1
    exact ⟨Finset.subset_union_right.trans h.1,
      Finset.subset_union_right.trans h.2.1,Finset.subset_union_right.trans h.2.2⟩
  rcases l with e|d|tag|pr
  · exact H
  · exact ⟨H.1.trans Finset.subset_union_left,H.2.1.trans Finset.subset_union_left,
      H.2.2.trans Finset.subset_union_left⟩
  · exact H
  · exact H

theorem actualExplicitMasterMandatoryQueryInOwnerJan02(o:Own)(q:Mand)
    (hq:q∈originalFullMandatoryQueries851 OG.sites OG.r OG.kind OG.anchors o):
    (MandatoryCore q).raw⊆(actualExplicitMasterMandatoryOwnerReadPacketJan02
      (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
      (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
      (anchorsTag:=anchorsTag)(covered:=covered)(pot:=pot)(mandatoryExtra:=mandatoryExtra) o).raw ∧
    (MandatoryCore q).z⊆(actualExplicitMasterMandatoryOwnerReadPacketJan02
      (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
      (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
      (anchorsTag:=anchorsTag)(covered:=covered)(pot:=pot)(mandatoryExtra:=mandatoryExtra) o).z ∧
    (MandatoryCore q).held⊆(actualExplicitMasterMandatoryOwnerReadPacketJan02
      (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
      (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
      (anchorsTag:=anchorsTag)(covered:=covered)(pot:=pot)(mandatoryExtra:=mandatoryExtra) o).held:=by
  classical
  let qs:=originalFullMandatoryQueries851 OG.sites OG.r OG.kind OG.anchors o
  let fs:=originalFullFrozenFor851 OG.sites OG.r OG.frozen OG.fsite o
  have h0:=(actualExplicitMandatoryPacketFoldContainsJan02 FullMandatory qs.toList
    ({raw:=fs}:Packet)).2 q (Finset.mem_toList.mpr hq)
  have h1:=actualExplicitMasterMandatoryCoreInQueryJan02
    (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
    (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
    (anchorsTag:=anchorsTag)(covered:=covered)(pot:=pot)(mandatoryExtra:=mandatoryExtra) q
  exact ⟨h1.1.trans h0.1,h1.2.1.trans h0.2.1,h1.2.2.trans h0.2.2⟩

/-- The literal grouped short raw source contains the actual
six-row analytic packet and every selected direct negative
affine row's exact active coordinate read. -/
def actualExplicitMasterRawShortCoreJan02(p:Rraw):Packet:=CoreReads (.rawShort p)

theorem actualExplicitMasterRawShortCoreIncludesJan02(p:Rraw):
    (RawEnergyCore p.val.1 p.val.2 true).raw⊆(actualExplicitMasterRawShortCoreJan02 p).raw∧
    (∀a:InputRow F B,
      (match p.val.2 with
       | .inl f=>∃i c,a=.inl (f,i,c)
       | .inr (.inl b)=>∃c,a=.inr (b,c)
       | _=>False)→OG.selected p.val.1 a=true→
      (affineCurrent p.val.1 a).z⊆(actualExplicitMasterRawShortCoreJan02 p).z):=by
  classical
  unfold actualExplicitMasterRawShortCoreJan02
  let h:=p.val.1
  let E:=RawEnergyCore h p.val.2 true
  cases hp:p.val.2 with
  | inl f=>
    let L:=((Finset.univ:Finset (Fin 2×Fin 3)).filter fun ic=>OG.selected h (.inl (f,ic.1,ic.2))=true).toList
    let P:=fun ic:Fin 2×Fin 3=>affineCurrent h (.inl (f,ic.1,ic.2))
    have hh:=actualExplicitMandatoryPacketFoldContainsJan02 P L E
    refine ⟨hh.1.1.trans Finset.subset_union_left,?_⟩
    intro a ha hs
    obtain ⟨i,c,rfl⟩:=ha
    have hm:(i,c)∈L:=by simp [L,hs]
    exact (hh.2 (i,c) hm).2.1.trans Finset.subset_union_left
  | inr q=>
    cases q with
    | inl b=>
      let L:=((Finset.univ:Finset (Fin 3)).filter fun c=>OG.selected h (.inr (b,c))=true).toList
      let P:=fun c:Fin 3=>affineCurrent h (.inr (b,c))
      have hh:=actualExplicitMandatoryPacketFoldContainsJan02 P L E
      refine ⟨hh.1.1.trans Finset.subset_union_left,?_⟩
      intro a ha hs
      obtain ⟨c,rfl⟩:=ha
      have hm:c∈L:=by simp [L,hs]
      exact (hh.2 c hm).2.1.trans Finset.subset_union_left
    | inr q=>
      exact ⟨Finset.subset_union_left,fun a hfalse=>False.elim hfalse⟩

theorem actualExplicitMasterRawShortCoreActiveColsJan02(p:Rraw)(a:InputRow F B)
    (ha:match p.val.2 with
       | .inl f=>∃i c,a=.inl (f,i,c)
       | .inr (.inl b)=>∃c,a=.inr (b,c)
       | _=>False)
    (hs:OG.selected p.val.1 a=true)(i:Act)
    (hi:(w0.loc i).1∈actualOldAffinePotentialPhysical432 T cut (p.val.1,a)):
    i∈(actualExplicitMasterRawShortCoreJan02 p).z:=by
  apply (actualExplicitMasterRawShortCoreIncludesJan02 p).2 a ha hs
  have hact:actualActiveLink sites C.gaugeStep.L r Tree (w0.loc i).1=true:=by
    simpa [actualOldOrdinaryNativeWindows432,actualOldOrdinaryActiveCols432] using i.property
  have hp:(w0.loc i)∈actualOldAffineActivePotential432 T cut sites r Tree (p.val.1,a):=
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hi,hact⟩,Finset.mem_univ _⟩
  unfold actualOldAffinePacketCurrent432 actualOldAffineCurrentRowRead432 actualOldAffinePacketUnion432
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact Finset.mem_union_right _ hp

theorem actualExplicitMasterRawShortCoreReadIncludesJan02(p:Rraw):
    (actualExplicitMasterRawShortCoreJan02 p).raw⊆
      (actualExplicitMasterOptionalReadPacketJan02
        (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
        (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
        (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot)(extra:=extra) (.rawShort p)).raw ∧
    (actualExplicitMasterRawShortCoreJan02 p).z⊆
      (actualExplicitMasterOptionalReadPacketJan02
        (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
        (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
        (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot)(extra:=extra) (.rawShort p)).z:=by
  unfold actualExplicitMasterOptionalReadPacketJan02 actualExplicitMasterRawShortCoreJan02
  dsimp only
  exact ⟨Finset.subset_union_right.trans (actualExplicitPacketFoldRawContainsJan02 _ _),
    Finset.subset_union_right.trans (actualExplicitPacketFoldZContainsJan02 _ _)⟩

theorem actualExplicitMasterOptionalReentryJan02(p:Ticket):
    actualExplicitCurrentOptionalFullReadPacketFromSixNestedJan02
      (S:=S) (V:=V) (T:=T) (v:=v) (Qcopy:=Qcopy) (cut:=cut) (sites:=sites) (r:=r) (A:=A)
      (axialDecode:=axialDecode) (member:=member) (decode:=decode) (δF:=δF) (δQ:=δQ) (Cn:=Cn)
      (hδ:=hδ) (a:=a) (b:=b) (anchorsTag:=anchorsTag) (covered:=covered)
      (lab:=lab) (stages:=stages) (pot:=pot) (extra:=extra) p=
    actualExplicitMasterOptionalReadPacketJan02
      (S:=S) (V:=V) (T:=T) (v:=v) (Qcopy:=Qcopy) (cut:=cut) (sites:=sites) (r:=r)
      (axialDecode:=axialDecode) (member:=member) (decode:=decode) (δF:=δF) (δQ:=δQ) (Cn:=Cn)
      (anchorsTag:=anchorsTag) (covered:=covered)
      (lab:=lab) (stages:=stages) (pot:=pot) (extra:=extra) p:=by
  cases p <;> rfl

theorem actualExplicitMasterMandatoryReentryJan02(o:Own):
    actualExplicitCurrentMandatoryOwnerReadPacketFromSixNestedJan02
      (S:=S) (V:=V) (T:=T) (v:=v) (Qcopy:=Qcopy) (cut:=cut) (sites:=sites) (r:=r) (A:=A)
      (axialDecode:=axialDecode) (member:=member) (decode:=decode) (δF:=δF) (δQ:=δQ) (Cn:=Cn)
      (hδ:=hδ) (a:=a) (b:=b) (anchorsTag:=anchorsTag) (covered:=covered)
      (pot:=pot) (mandatoryExtra:=mandatoryExtra) o=
    actualExplicitMasterMandatoryOwnerReadPacketJan02
      (S:=S) (V:=V) (T:=T) (v:=v) (Qcopy:=Qcopy) (cut:=cut) (sites:=sites) (r:=r)
      (axialDecode:=axialDecode) (member:=member) (decode:=decode) (δF:=δF) (δQ:=δQ) (Cn:=Cn)
      (anchorsTag:=anchorsTag) (covered:=covered)
      (pot:=pot) (mandatoryExtra:=mandatoryExtra) o:=by
  rfl

end Mandatory
end Step17Source.Occupied.Marked
