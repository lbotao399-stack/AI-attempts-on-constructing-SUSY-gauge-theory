import ActualIntrinsicOptionalNonratioNumericsJan02
import ActualExplicitFreshPredictorPotentialJan02
import ActualIntrinsicOptionalNearQueryJan02
import ActualIntrinsicCompatibleFamilySeedReplayJan02
import ActualCorrectedCurrentDirectRowsJan02

/-! Actual literal canonical local mandatory/current option
source BEFORE Used graph selection. The original physical
ticket maps to its actual eligible subtype; actual nonratio
and ratio rows, default complete rare arguments, current
profile extras, hard arguments and both C presentations are
registered exactly as the direct master. No free packet
callback, numerical coefficient selection or global GB.
Source-only. -/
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
open Step17Source.Occupied.Reindex Step17Source.Occupied.ExplicitRawC234Jan02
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
variable (r:ℝ)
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
local instance : DecidableEq Owner:=Classical.decEq _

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
variable (δF δQ:ℝ)
local notation "Cn"=>4*((2*(C.gaugeStep.J+3)*C.gaugeStep.L+1:ℕ):ℝ)
local notation "G"=>actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn



local notation "Act"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "Packet"=>ActualOldCurrentReadPacket432 N.val M.val Act
local notation "Pr"=>ActualOldOwnerProfileKey432 F B N.val
local notation "Rraw"=>actualOldAnalyticOptionalRawRoster432 sites r OG.fine OG.noise OG.coarse OG.compl
local notation "Rmean"=>actualOldAnalyticOptionalMeanRoster432 OG.selected sites r OG.fine OG.noise
local notation "Dlabel"=>ExplicitDetLabel N
local notation "Dkeep"=>{p:Dlabel//explicitDetEligible S sites r p}
local notation "Rhaar"=>actualOldOptionalHaarRoster432 (N:=N)(M:=M) C.gaugeStep.L sites r Tree
local notation "QF"=>{p:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
  actualOldNativeEllTail432 cut p.1 p.2}
local notation "QC"=>{p:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
  actualOldNativeEllTail432 (cut/C.gaugeStep.L) p.1 p.2}

local notation "active"=>actualActiveLink sites C.gaugeStep.L r Tree
local notation "w0"=>actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r Tree
local notation "Col"=>Link N.val×Fin 3
local notation "Ratio"=>RatioLabel Col Col
variable (ratioKeep:Finset Ratio)
local notation "γ"=>↥(ratioKeep.filter (fun p=>∀c∈ratioEndpoints p,c∈Set.range w0.loc))
local notation "K2a"=>ActualOldLoopC2CoverKey432 N×ActualStationaryHChannel
local notation "K3a"=>ActualClassicalC3CoverKey432 N×ActualStationaryHChannel
local notation "K4a"=>ActualClassicalC4CoverKey432 N×ActualStationaryHChannel
local notation "PhysicalTicket"=>ExplicitGaugeOptionalTicket Pr (H×RawRow F B Cc Ccpl)
  (H×InputRow F B) Dlabel (Link N.val)
  (H×F×(ActualOldNativeEllColumn432×ActualOldNativeEllColumn432))
  (H×Cc×(ActualOldNativeEllColumn432×ActualOldNativeEllColumn432)) K2a K3a K4a Ratio
local notation "NativeTicket"=>ExplicitGaugeOptionalTicket (actualOldOptionalDefaultRoster432 OG)
  Rraw Rmean Dkeep Rhaar (H×F×QF) (H×Cc×QC) K2a K3a K4a γ
/-- The actual fixed physical ticket type, independent of
selected primary rank and numerical local Used. -/
abbrev ActualIntrinsicCurrentPhysicalTicketTypeJan02:Type:=PhysicalTicket
/-- Actual native eligible ticket source on this canonical
physical seed/owner/active selection. -/
abbrev ActualIntrinsicCurrentNativeTicketTypeJan02:Type:=NativeTicket

variable (stages:{ls:List ActualOldLoopStage432//ls.map ActualOldLoopStage432.classical=S.before})
local notation "pot"=>fun _ q=>actualExplicitFreshPredictorPotentialJan02 C.gaugeStep cut q

def actualIntrinsicCurrentRatioActiveLabelJan02 (p:γ):RatioLabel Col Act:=by
  classical
  let h:= (Finset.mem_filter.mp p.property).2
  let inv:=fun c (hc:c∈ratioEndpoints p.val)=>Classical.choose (h c hc)
  exact match hp:p.val with
    | .linear c=>.linear (inv c (by simp [hp,ratioEndpoints]))
    | .quadratic c d x xs=>.quadratic (inv c (by simp [hp,ratioEndpoints]))
        (inv d (by simp [hp,ratioEndpoints])) x xs

def actualIntrinsicCurrentRatioRawLabelJan02(p:RatioLabel Col Act):Ratio:=
  match p with
  | .linear a=>.linear (w0.loc a)
  | .quadratic a b x xs=>.quadratic (w0.loc a) (w0.loc b) x xs

theorem actualIntrinsicCurrentRatioLabelExactJan02(p:γ):
    actualIntrinsicCurrentRatioRawLabelJan02 S V v cut Qcopy q r
      (actualIntrinsicCurrentRatioActiveLabelJan02 S V v cut Qcopy q r ratioKeep p)=p.val:=by
  classical
  unfold actualIntrinsicCurrentRatioActiveLabelJan02 actualIntrinsicCurrentRatioRawLabelJan02
  split <;> simp_all [Classical.choose_spec]

def actualIntrinsicCurrentRatioLabJan02:γ↪RatioLabel Col Act where
  toFun:=actualIntrinsicCurrentRatioActiveLabelJan02 S V v cut Qcopy q r ratioKeep
  inj' := by
    intro a b h
    apply Subtype.ext
    simpa [actualIntrinsicCurrentRatioLabelExactJan02] using
      congrArg (actualIntrinsicCurrentRatioRawLabelJan02 S V v cut Qcopy q r) h
local notation "lab"=>actualIntrinsicCurrentRatioLabJan02 S V v cut Qcopy q r ratioKeep

/-- Same actual original eligible local ticket subtypes;
all physical static labels are decoded before graph. -/
def actualIntrinsicCurrentTicketDecodeJan02(p:PhysicalTicket):Option NativeTicket:=by
  classical
  exact match p with
  | .default q0=>if h:q0∈actualOldOptionalDefaultRoster432 OG then some (.default ⟨q0,h⟩) else none
  | .rawShort q0=>if h:q0∈Rraw then some (.rawShort ⟨q0,h⟩) else none
  | .meanShort q0=>if h:q0∈Rmean then some (.meanShort ⟨q0,h⟩) else none
  | .determinant q0=>if h:explicitDetEligible S sites r q0 then some (.determinant ⟨q0,h⟩) else none
  | .haar q0=>if h:q0∈Rhaar then some (.haar ⟨q0,h⟩) else none
  | .fineTail q0=>if h:actualOldNativeEllTail432 cut q0.2.2.1 q0.2.2.2 then
      some (.fineTail (q0.1,q0.2.1,⟨q0.2.2,h⟩)) else none
  | .coarseTail q0=>if h:actualOldNativeEllTail432 (cut/C.gaugeStep.L) q0.2.2.1 q0.2.2.2 then
      some (.coarseTail (q0.1,q0.2.1,⟨q0.2.2,h⟩)) else none
  | .loopC2 p b=>some (.loopC2 p b)
  | .classicalC3 p b=>some (.classicalC3 p b)
  | .classicalC4 p b=>some (.classicalC4 p b)
  | .ratio p=>if hp:p∈(ratioKeep.filter (fun q=>∀c∈ratioEndpoints q,c∈Set.range w0.loc)) then
      some (.ratio ⟨p,hp⟩) else none

local notation "readPacket"=>fun p:NativeTicket=>actualExplicitMasterOptionalReadPacketJan02
  (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
  (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
  (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot)(extra:=fun _=>{}) p
local notation "numericPacket"=>fun p:NativeTicket=>actualExplicitMasterOptionalNumericPacketJan02
  (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
  (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
  (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab)(stages:=stages)(pot:=pot) p
local notation "DefaultRaw" p=>actualOldCurrentDefaultRawReads432 G X p
local notation "DefaultArgs" p=>(actualCorrectedDefaultRareArgsJan02 (m:=M.val) active
  (fun _=>DefaultRaw p) p).toList

/-- Actual mandatory owner packet, same shared physical
row queries and frozen source as the original direct master. -/
def actualIntrinsicCurrentMandatoryPacketJan02(o:Owner):Packet:=
  actualExplicitMasterMandatoryOwnerReadPacketJan02
    (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
    (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
    (anchorsTag:=anchorsTag)(covered:=covered)(pot:=pot)(mandatoryExtra:=fun _=>{}) o

/-- Base original optional packet, including all default
rare arguments and true ratio endpoint color closure.
Profile/role-specific extensions are added separately. -/
def actualIntrinsicCurrentOptionalBasePacketJan02(p:NativeTicket):Packet:=
  let P:=readPacket p
  match p with
  | .default q=>
    let es:Finset (Link N.val):=(DefaultArgs q.val).toFinset
    let js:=actualOldCurrentPhysicalCoordinateUsed432 w0 es
    let cols:=es.product Finset.univ
    let R:=cols.toList.foldl (fun acc k=>actualOldCurrentReadPacketUnion432 acc
      (actualOldAffineColumnFullCurrent432 T C.cutC cut sites r Tree v.tc v.rsel w0 k))
      {columns:=cols,z:=js}
    actualOldCurrentReadPacketUnion432 P R
  | .ratio _=>{P with z:=actualRatioEndpointColorClosureJan02 w0.loc P.z}
  | _=>P

def actualIntrinsicCurrentProfileBasePacketJan02(P:Packet):Packet:=
  (actualCorrectedProfileFineColumnsJan02 w0 active P).toList.foldl
    (fun acc c=>let Q:=actualOldAffinePaddedColumnFullCurrent432 T cut sites r Tree C.cutC w0 v.tc v.rsel c
      actualOldCurrentReadPacketUnion432 acc {Q with z:=∅}) P

def actualIntrinsicCurrentProfileAtRootJan02(P:Packet)(root:Site M.val):Packet:=
  let Q:=actualIntrinsicCurrentProfileBasePacketJan02 S V T v cut Qcopy q r P
  actualOldCurrentReadPacketUnion432 Q
    (actualCorrectedProfileExtraJan02 w0 active C.gaugeStep root Q)

def actualIntrinsicCurrentMeanNumericPacketJan02(p:Rmean):Packet:=
  ((Finset.univ:Finset Rmean).filter
    (fun t=>t.val∈actualCorrectedMeanShortDirectRowsJan02 p.val.1 p.val.2)).toList.foldl
      (fun acc t=>actualOldCurrentReadPacketUnion432 acc (numericPacket (.meanShort t))) {}

def actualIntrinsicCurrentHardPacketJan02(E:Finset (Link N.val)):Packet:=
  actualIntrinsicCurrentProfileBasePacketJan02 S V T v cut Qcopy q r
    {raw:=E,columns:=E.product Finset.univ,z:=actualOldCurrentPhysicalCoordinateUsed432 w0 E}

-- Same original three scalar physical sources BEFORE
-- choosing raw/short numerical presentation.
local notation "CKey"=>K2a⊕(K3a⊕K4a)
local instance : DecidableEq CKey:=Classical.decEq _
def actualIntrinsicCurrentCRecordJan02:CKey→ActualCScalarRecord N
  | .inl p=>.inl (explicitLoopRecord S stages p)
  | .inr (.inl p)=>.inr (.inl (explicitC3Record S p))
  | .inr (.inr p)=>.inr (.inr (explicitC4Record S p))
local notation "Crec"=>actualIntrinsicCurrentCRecordJan02 S stages
def actualIntrinsicCurrentCTicketJan02(p:CKey)(short:Bool):NativeTicket:=
  match p with
  | .inl q=>.loopC2 q short
  | .inr (.inl q)=>.classicalC3 q short
  | .inr (.inr q)=>.classicalC4 q short
local notation "Cticket"=>actualIntrinsicCurrentCTicketJan02

def actualIntrinsicCurrentCOuterHullJan02(p:CKey):ActualOldOccupiedShortAxialHull432 N M:=
  actualCFreshOuterHull C.gaugeStep.L C.cutF (Crec p)
    (centeredAxisRoute (physicalParent (m:=M.val) C.gaugeStep.L
      (actualCScalarRoot C.cutF (Crec p))))
local notation "Chull"=>actualIntrinsicCurrentCOuterHullJan02 S stages

def actualIntrinsicCurrentCPrePacketJan02(p:CKey):Packet:=
  let P:=actualOldCurrentReadPacketUnion432 (readPacket (Cticket p false)) (readPacket (Cticket p true))
  if actualCDeclaredShortLengthOK r C.cutF (Crec p)
      (actualCDeclaredFresh C.cutF (Crec p) P.raw) then
    actualOldCurrentReadPacketUnion432 P {held:=actualCOuterCoarseReads (Chull p) C.gaugeStep.L}
  else P
local notation "Cpre"=>actualIntrinsicCurrentCPrePacketJan02 S V T v cut Qcopy q r KPacking Klocal
  axialDecode member decode δF δQ ratioKeep stages
local notation "Cdeclared"=>fun p:CKey=>actualCDeclaredFresh C.cutF (Crec p) (Cpre p).raw

def actualIntrinsicCurrentCPreProjectedJan02(p:CKey):Finset (NativeSite M.val):=
  let P:=Cpre p
  ordinaryOutputCompleteSupport C.gaugeStep.L
    {base:=actualOldPhysicalLinkEndpoints432 P.raw,paths:=[],slots:=∅,
      comparisonDeletedSlots:=∅,positiveTests:=∅,negativeTests:=∅,priorityReads:=∅,
      repairReads:=∅,tagLawReads:=∅,frozenReads:=∅,
      windowReads:=P.columns.image (fun c=>c.1.1)∪
        ((actualOldComponentCoordinates432 w0 P.raw P.z).biUnion w0.patch).image (fun c=>c.1.1),
      outputSupport:=(actualOldPhysicalLinkEndpoints432 P.held∪P.siteTags∪
        actualOldPhysicalLinkEndpoints432 P.bondTags).image toNativeSite}
local notation "Cproj"=>actualIntrinsicCurrentCPreProjectedJan02 S V T v cut Qcopy q r KPacking Klocal
  axialDecode member decode δF δQ ratioKeep stages
variable (Cj:ℝ)
variable (hCStencil:∀p:CKey,actualCDeclaredShortLengthOK r C.cutF (Crec p) (Cdeclared p)=true→
  actualCShortProjectedRaw (M:=M) C.gaugeStep.L C.cutF (Crec p) (Cdeclared p)∪
    Cproj p∪((actualCGuardEndpoints (Cpre p).raw).image
      (nativeCenteredParent (m:=M.val) C.gaugeStep.L))⊆
    actualCShortRectangle (M:=M) C.gaugeStep.L C.cutF r Cj (Crec p))
variable (hCLift:∀p:CKey,actualCDeclaredShortLengthOK r C.cutF (Crec p) (Cdeclared p)=true→
  0≤Cj*r∧10*Cj*r<(M.val:ℝ))
local notation "Cextra"=>(⟨Cproj,fun p=>(Cpre p).raw,hCStencil,hCLift⟩:
  ActualCExtraShortRead (M:=M) C.gaugeStep.L r Cj C.cutF Crec Cdeclared)

/-- The two genuine original geometric receipts on the
actual computed C source. These are not short/raw Boolean
choices, and are checked independently of numerical U. -/
abbrev ActualIntrinsicCurrentCStencilReceiptJan02:Prop:=
  ∀p:CKey,actualCDeclaredShortLengthOK r C.cutF (Crec p) (Cdeclared p)=true→
    actualCShortProjectedRaw (M:=M) C.gaugeStep.L C.cutF (Crec p) (Cdeclared p)∪
      Cproj p∪((actualCGuardEndpoints (Cpre p).raw).image
        (nativeCenteredParent (m:=M.val) C.gaugeStep.L))⊆
      actualCShortRectangle (M:=M) C.gaugeStep.L C.cutF r Cj (Crec p)

abbrev ActualIntrinsicCurrentCLiftReceiptJan02:Prop:=
  ∀p:CKey,actualCDeclaredShortLengthOK r C.cutF (Crec p) (Cdeclared p)=true→
    0≤Cj*r∧10*Cj*r<(M.val:ℝ)
/-- Numerical C reentry consumes these SAME original
declared/raw and geometric short-selector sources. No new
whole-support callback or independent C root fit. -/
def actualIntrinsicCurrentCDeclaredJan02(p:CKey):ActualCDeclaredGeometry C.cutF (Crec p):=
  Cdeclared p
def actualIntrinsicCurrentCExtraJan02:ActualCExtraShortRead (M:=M) C.gaugeStep.L r Cj C.cutF Crec Cdeclared:=
  Cextra

local notation "Cshort"=>actualCScalarShort C.gaugeStep.L r Cj C.cutF Crec Cdeclared Cextra Tree sites
local notation "Cqueries"=>actualCScalarRemoteSeedReads C.gaugeStep.L r Cj C.cutF
  Crec Cdeclared Cextra Tree
local notation "Cclass"=>actualCScalarShortClassificationReads C.gaugeStep.L r Cj C.cutF Crec Cdeclared
local notation "Cfreeze"=>actualCScalarRemoteFreezeReads C.gaugeStep.L r Cj C.cutF
  Crec Cdeclared Cextra Tree

def actualIntrinsicCurrentCKeyOfTicketJan02(p:NativeTicket):Option CKey:=
  match p with
  | .loopC2 q _=>some (.inl q)
  | .classicalC3 q _=>some (.inr (.inl q))
  | .classicalC4 q _=>some (.inr (.inr q))
  | _=>none

/-- Exact original selected optional pregraph packet, never
use only the light numerical profile packet as the graph
source. Both raw and short C metadata are included; only
the original actual selected presentation contributes the
numerical C Mayer later. -/
def actualIntrinsicCurrentOptionalPregraphPacketJan02(p:NativeTicket):Packet:=
  let P:=actualIntrinsicCurrentOptionalBasePacketJan02 S V T v cut Qcopy q r KPacking Klocal
    axialDecode member decode δF δQ ratioKeep stages p
  match p with
  | .rawShort a=>actualOldCurrentReadPacketUnion432 P
      (actualIntrinsicCurrentProfileAtRootJan02 S V T v cut Qcopy q r (numericPacket p)
        (fromNativeSite (rawAnchor (OG.fine a.val.1) (OG.noise a.val.1)
          (OG.coarse a.val.1) (OG.compl a.val.1) a.val.2)))
  | .meanShort a=>actualOldCurrentReadPacketUnion432 P
      (actualIntrinsicCurrentProfileAtRootJan02 S V T v cut Qcopy q r
        (actualIntrinsicCurrentMeanNumericPacketJan02 S V T v cut Qcopy q r KPacking Klocal
          axialDecode member decode δF δQ ratioKeep stages a)
        (fromNativeSite (physicalAffineAnchor (OG.fine a.val.1) (OG.noise a.val.1) a.val.2)))
  | .determinant a=>match a.val with
      | .localPair e=>actualOldCurrentReadPacketUnion432 P
          (actualIntrinsicCurrentProfileAtRootJan02 S V T v cut Qcopy q r (numericPacket p)
            (actualCorrectedCurrentLinkRootJan02 S e))
      | _=>P
  | .haar a=>actualOldCurrentReadPacketUnion432 P
      (actualIntrinsicCurrentProfileAtRootJan02 S V T v cut Qcopy q r (numericPacket p)
        (actualCorrectedCurrentLinkRootJan02 S a.val))
  | .default a=>actualOldCurrentReadPacketUnion432 P
      (actualIntrinsicCurrentHardPacketJan02 S V T v cut Qcopy q r (DefaultRaw a.val))
  | .fineTail a=>actualOldCurrentReadPacketUnion432 P
      (actualIntrinsicCurrentHardPacketJan02 S V T v cut Qcopy q r
        ((actualOldNativeEllPairRead432 v.t v.rsel a.2.1 a.2.2.val.1 a.2.2.val.2).image
          (actualOldOrdinarySignedNativeStored432 C.cutF a.1)))
  | .loopC2 a _=>let k:CKey:=.inl a
      actualOldCurrentReadPacketUnion432 P (actualOldCurrentReadPacketUnion432 (Cpre k)
        {raw:=(Cdeclared k).rawReads,siteTags:=actualCPhysicalTreeTagReads C.gaugeStep (Cfreeze k)})
  | .classicalC3 a _=>let k:CKey:=.inr (.inl a)
      actualOldCurrentReadPacketUnion432 P (actualOldCurrentReadPacketUnion432 (Cpre k)
        {raw:=(Cdeclared k).rawReads,siteTags:=actualCPhysicalTreeTagReads C.gaugeStep (Cfreeze k)})
  | .classicalC4 a _=>let k:CKey:=.inr (.inr a)
      actualOldCurrentReadPacketUnion432 P (actualOldCurrentReadPacketUnion432 (Cpre k)
        {raw:=(Cdeclared k).rawReads,siteTags:=actualCPhysicalTreeTagReads C.gaugeStep (Cfreeze k)})
  | _=>P

/-- Recompute actual short/raw physical variant, rejecting a
static ticket with wrong variant. The packet is selected
by original geometry only, never numerical value. -/
def actualIntrinsicCurrentOptionalSourceLegalJan02(p:NativeTicket):Prop:=
  match p with
  | .loopC2 a s=>s=Cshort (.inl a)
  | .classicalC3 a s=>s=Cshort (.inr (.inl a))
  | .classicalC4 a s=>s=Cshort (.inr (.inr a))
  | _=>True

/-- Exact physical anchors of the original eligible optional
near tests. They are structural incidence (NOT the full H304
near ball, additional raw/Z or a numerical factor). Register
these original center/endpoint tokens before the fresh graph
so reverse-family compatibility does not depend on an implicit
anchor-in-support premise. -/
def actualIntrinsicCurrentOptionalNearAnchorsJan02(p:NativeTicket):Finset (NativeSite M.val):=
  match p with
  | .default a=>OG.anchorsPr a.val
  | .rawShort a=>{rawAnchor (OG.fine a.val.1) (OG.noise a.val.1)
      (OG.coarse a.val.1) (OG.compl a.val.1) a.val.2}
  | .meanShort a=>{physicalAffineAnchor (OG.fine a.val.1) (OG.noise a.val.1) a.val.2}
  | .determinant a=>match a.val with
    | .localPair e=>actualOldDetPhysicalAnchors432 (m:=M.val) C.gaugeStep.L e
    | _=>∅
  | .haar a=>actualOldDetPhysicalAnchors432 (m:=M.val) C.gaugeStep.L a.val
  | _=>∅

def actualIntrinsicCurrentOptionalNearSitesJan02(p:NativeTicket):Finset (NativeSite M.val):=
  match p with
  | .default a=>actualIntrinsicDefaultNearSitesJan02 (M:=M) r OG a.val
  | .rawShort a=>actualIntrinsicRawShortNearSitesJan02 (M:=M) r OG a.val
  | .meanShort a=>actualIntrinsicMeanShortNearSitesJan02 (M:=M) r OG a.val
  | .determinant a=>actualIntrinsicDetNearSitesJan02 (N:=N)(M:=M) C.gaugeStep.L r a.val
  | .haar a=>actualIntrinsicHaarNearSitesJan02 (N:=N)(M:=M) C.gaugeStep.L r a.val
  | _=>∅

def actualIntrinsicCurrentCQuerySupportJan02(p:NativeTicket):Finset (NativeSite M.val):=
  match actualIntrinsicCurrentCKeyOfTicketJan02 p with
  | none=>∅
  | some k=>Cqueries k∪Cclass k∪
    ((actualCReverseSeedLabels X C.gaugeStep.L id (Cqueries k∪Cclass k)).biUnion
      (actualCorrectedPossibleSeedSitesJan02 X C.gaugeStep.L id))∪
    ((actualOldPhysicalLinkEndpoints432 (Cfreeze k)).image (nativeCenteredParent (m:=M.val) C.gaugeStep.L))

def actualIntrinsicCurrentTypedSeedQueriesJan02(p:NativeTicket):Finset RawSeed:=
  let near:=actualIntrinsicCurrentOptionalNearSitesJan02 S V T v cut Qcopy q r KPacking Klocal ratioKeep p
  actualCReverseSeedLabels X C.gaugeStep.L id near∪
    (match actualIntrinsicCurrentCKeyOfTicketJan02 p with
     | none=>∅
     | some k=>actualCReverseSeedLabels X C.gaugeStep.L id (Cqueries k∪Cclass k))

/-- Literal structural physical scalar root, retained even
if actual C numerical coefficient is zero. -/
def actualIntrinsicCurrentScalarRootReadJan02(p:NativeTicket):List (ActualOldPhysicalRead432 N.val M.val):=
  match actualIntrinsicCurrentCKeyOfTicketJan02 p with
  | none=>[]
  | some k=>[.fineSite ((siteEquiv N C.cutF).symm (match Crec k with
      | .inl a=>a.root | .inr (.inl a)=>a.root | .inr (.inr a)=>a.root))]

/-- Full direct local pregraph source receipt for one fixed
physical optional ticket. The native record is unique by
actual Option decode and original short/raw gate. The packet,
query and root are computed from it, not arbitrary fields. -/
structure ActualIntrinsicCurrentSelectedPregraphDataJan02(p:PhysicalTicket) where
  native:NativeTicket
  exact:actualIntrinsicCurrentTicketDecodeJan02 S V T v cut Qcopy q r KPacking Klocal ratioKeep p=some native
  legal:actualIntrinsicCurrentOptionalSourceLegalJan02 S V T v cut Qcopy q r KPacking Klocal
    axialDecode member decode δF δQ ratioKeep stages Cj hCStencil hCLift native

def actualIntrinsicCurrentSelectedPregraphDecodeJan02(p:PhysicalTicket):
    Option (ActualIntrinsicCurrentSelectedPregraphDataJan02 S V T v cut Qcopy q r KPacking Klocal
      axialDecode member decode δF δQ ratioKeep stages Cj hCStencil hCLift p):=by
  classical
  exact match h:actualIntrinsicCurrentTicketDecodeJan02 S V T v cut Qcopy q r KPacking Klocal ratioKeep p with
  | none=>none
  | some v0=>if h0:actualIntrinsicCurrentOptionalSourceLegalJan02 S V T v cut Qcopy q r KPacking Klocal
      axialDecode member decode δF δQ ratioKeep stages Cj hCStencil hCLift v0 then
      some ⟨v0,h,h0⟩ else none

variable (p:PhysicalTicket)
variable (data:ActualIntrinsicCurrentSelectedPregraphDataJan02 S V T v cut Qcopy q r KPacking Klocal
  axialDecode member decode δF δQ ratioKeep stages Cj hCStencil hCLift p)

def actualIntrinsicCurrentSelectedPacketJan02:Packet:=
  actualIntrinsicCurrentOptionalPregraphPacketJan02 S V T v cut Qcopy q r KPacking Klocal
    axialDecode member decode δF δQ ratioKeep stages Cj hCStencil hCLift data.native

def actualIntrinsicCurrentSelectedQuerySupportJan02:Finset (NativeSite M.val):=
  actualIntrinsicCurrentCQuerySupportJan02 S V T v cut Qcopy q r KPacking Klocal
    axialDecode member decode δF δQ ratioKeep stages Cj hCStencil hCLift data.native∪
  actualIntrinsicCurrentOptionalNearAnchorsJan02 S V T v cut Qcopy q r KPacking Klocal ratioKeep data.native

def actualIntrinsicCurrentSelectedTypedQueriesJan02:Finset RawSeed:=
  actualIntrinsicCurrentTypedSeedQueriesJan02 S V T v cut Qcopy q r KPacking Klocal
    axialDecode member decode δF δQ ratioKeep stages Cj hCStencil hCLift data.native

/-- Optional-near query identities are eligibility tests,
not per-owner joined graph membership. C geometry is the
separate true joining query. -/
def actualIntrinsicCurrentSelectedNearQueriesJan02:Finset RawSeed:=
  actualCReverseSeedLabels X C.gaugeStep.L id
    (actualIntrinsicCurrentOptionalNearSitesJan02 S V T v cut Qcopy q r KPacking Klocal ratioKeep data.native)

/-- Direct original native near anchor-to-hit implication.
All actual original kind radii are ≤304, so their genuine
physical anchors in X force exactly this seed identity hit. -/
theorem actualIntrinsicCurrentNativeNearHitJan02(native:NativeTicket)(hr:0≤r)(Y:Finset (NativeSite M.val))
    (hA:actualIntrinsicCurrentOptionalNearAnchorsJan02 S V T v cut Qcopy q r KPacking Klocal ratioKeep native⊆Y):
    actualCReverseSeedLabels X C.gaugeStep.L id
      (actualIntrinsicCurrentOptionalNearSitesJan02 S V T v cut Qcopy q r KPacking Klocal ratioKeep native)⊆
      actualIntrinsicMandatoryIdentityHitQueryJan02 X C.gaugeStep.L r Y:=by
  classical
  unfold actualIntrinsicCurrentOptionalNearSitesJan02 actualIntrinsicCurrentOptionalNearAnchorsJan02 at hA ⊢
  cases native <;> simp only [] at hA ⊢
  case default a=>
    unfold actualIntrinsicDefaultNearSitesJan02
    apply actualIntrinsicOptionalNearSubsetHitJan02 X C.gaugeStep.L r hr _ _ _ Y hA
    linarith [(originalShortMandatoryRadius851 (actualOldOwnerProfileKind432 a.val)).2]
  case rawShort a=>
    unfold actualIntrinsicRawShortNearSitesJan02
    exact actualIntrinsicOptionalNearSubsetHitJan02 X C.gaugeStep.L r hr _
      (by norm_num [OriginalShortMandatoryKind851.radius]) _ Y hA
  case meanShort a=>
    unfold actualIntrinsicMeanShortNearSitesJan02
    exact actualIntrinsicOptionalNearSubsetHitJan02 X C.gaugeStep.L r hr _
      (by norm_num [OriginalShortMandatoryKind851.radius]) _ Y hA
  case determinant a=>
    cases he:a.val <;> simp only [he,actualIntrinsicDetNearSitesJan02] at hA ⊢
    all_goals try simp [actualCReverseSeedLabels]
    exact actualIntrinsicOptionalNearSubsetHitJan02 X C.gaugeStep.L r hr _
      (by norm_num [OriginalShortMandatoryKind851.radius]) _ Y hA
  case haar a=>
    unfold actualIntrinsicHaarNearSitesJan02
    exact actualIntrinsicOptionalNearSubsetHitJan02 X C.gaugeStep.L r hr _
      (by norm_num [OriginalShortMandatoryKind851.radius]) _ Y hA
  all_goals simp [actualCReverseSeedLabels]

theorem actualIntrinsicCurrentSelectedNearHitJan02(hr:0≤r)(Y:Finset (NativeSite M.val))
    (hA:actualIntrinsicCurrentOptionalNearAnchorsJan02 S V T v cut Qcopy q r KPacking Klocal ratioKeep data.native⊆Y):
    actualIntrinsicCurrentSelectedNearQueriesJan02 S V T v cut Qcopy q r KPacking Klocal
      axialDecode member decode δF δQ ratioKeep stages Cj hCStencil hCLift p data⊆
      actualIntrinsicMandatoryIdentityHitQueryJan02 X C.gaugeStep.L r Y:=
  actualIntrinsicCurrentNativeNearHitJan02 S V T v cut Qcopy q r KPacking Klocal ratioKeep data.native hr Y hA

def actualIntrinsicCurrentSelectedCJoinQueriesJan02:Finset RawSeed:=
  match actualIntrinsicCurrentCKeyOfTicketJan02 data.native with
  | none=>∅
  | some k=>actualCReverseSeedLabels X C.gaugeStep.L id (Cqueries k∪Cclass k)

theorem actualIntrinsicCurrentSelectedQuerySplitJan02:
    actualIntrinsicCurrentSelectedTypedQueriesJan02 S V T v cut Qcopy q r KPacking Klocal
      axialDecode member decode δF δQ ratioKeep stages Cj hCStencil hCLift p data=
      actualIntrinsicCurrentSelectedNearQueriesJan02 S V T v cut Qcopy q r KPacking Klocal
        axialDecode member decode δF δQ ratioKeep stages Cj hCStencil hCLift p data∪
      actualIntrinsicCurrentSelectedCJoinQueriesJan02 S V T v cut Qcopy q r KPacking Klocal
        axialDecode member decode δF δQ ratioKeep stages Cj hCStencil hCLift p data:=rfl

def actualIntrinsicCurrentSelectedRootReadsJan02:List (ActualOldPhysicalRead432 N.val M.val):=
  actualIntrinsicCurrentScalarRootReadJan02 S V T v cut Qcopy q r KPacking Klocal ratioKeep stages data.native

/-- True default rare ordinal range on the actual original
complete distinct raw argument list. Nondefault has no
default list; a missing selected default representative
is structural absence, not an identity factor. -/
def actualIntrinsicCurrentSelectedDefaultArgsJan02:Option (List (Link N.val)):=
  match data.native with
  | .default a=>some (DefaultArgs a.val)
  | _=>none

end
end Step17Source.Occupied.Marked
