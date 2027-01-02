import ActualIntrinsicOwnerChartJan02
import ActualIntrinsicPhysicalCDecodeJan02
import ActualCorrectedCurrentNonratioJan02
import ActualExplicitGaugeMasterReadsJan02
import ActualCProtectedOuterHeldJan02
import ActualCorrectedShortAffineTouchingRowsJan02
import ActualCorrectedCurrentDirectRowsJan02
import B7ActualOldAnalyticPairedRawEnergy432
import ActualIntrinsicOptionalNearQueryJan02

/-! Literal intrinsic local nonratio primitive current workers
on the exact canonical local A and original shared chart.
Physical packet is the actual local registered numeric/source
profile packet; no global optional index, p:GB or Group. -/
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

variable (ownerKeys:Finset (Finset RawSeed))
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
local notation "OV"=>actualIntrinsicCanonicalOwnerValuesJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
  raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b j0 β χowner rho δ W cchart
local notation "active"=>actualActiveLink sites C.gaugeStep.L r Tree
local notation "Dcopy"=>fun h=>(actualExplicitCopiedInputQJan02 P V v cut Qcopy h).eval
variable (χout:ℝ→ℝ)(CL:ℝ)(dout:ℕ)
local notation "width"=>actualCOuterRadius CL dout r v

/-- Literal original RawShort selected negative affine input
row group, not another arbitrary list of row labels. -/
def actualIntrinsicRawShortDirectRowsJan02(p:H×RawRow F B Cc Ccpl):
    Finset (ActualOldAllChannelInputRow432 N M):=by
  classical
  exact match p.2 with
  | .inl f=>((Finset.univ:Finset (Fin 2×Fin 3)).filter fun ic=>
      OG.selected p.1 (.inl (f,ic.1,ic.2))=true).image
        (fun ic=>(p.1,.inl (f,ic.1,ic.2)))
  | .inr (.inl b)=>((Finset.univ:Finset (Fin 3)).filter fun c=>
      OG.selected p.1 (.inr (b,c))=true).image
        (fun c=>(p.1,.inr (b,c)))
  | .inr (.inr _)=>∅

/-- Actual same original physical RawShort analytic source
on the canonical local chart and actual registered numeric
profile packet. Its selected true source membership is
checked by the intrinsic ticket decoder below. -/
def actualIntrinsicRawShortMayerJan02(p:H×RawRow F B Cc Ccpl)(Q:Packet)(z:A.used→ℝ):ℂ:=
  let direct:=actualIntrinsicRawShortDirectRowsJan02 S V T v cut Qcopy q r KPacking Klocal p
  let Fargs:=actualCorrectedProfileFineArgsJan02 A.w active Q
  let Cargs:=actualCorrectedProfileCoarseArgsJan02 C.gaugeStep Q
  let localRows:=actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree A.w direct Fargs
  let Uan:=actualCorrectedShortAffineNativeFieldJan02 A Dcopy OG.selected localRows UF A.frozen z
  let Qan:=actualOldAnalyticMinQ432 G Uan
  let Dan:=fun h=>(registeredOrdinaryInput (actualOldDiagonalHistory432 C.gaugeHs)
    C.gaugeStep C.row v (actualOldOrdinarySignedNativeField432 N A.cut Uan h)
    (actualOldOrdinarySignedNativeField432 N A.cut A.Ubar h)
    (actualOldOrdinarySignedNativeField432 M C.cutC V h)
    (actualOldOrdinarySignedNativeField432 M C.cutC Qan h) cut).eval
  let root:=fromNativeSite (rawAnchor (OG.fine p.1) (OG.noise p.1)
    (OG.coarse p.1) (OG.compl p.1) p.2)
  let out:=actualCorrectedShortAffineProfileJan02 A Dcopy OG.selected localRows
    V (actualCorrectedProfileAxialFrameJan02 V root) χout width active Cargs.toList Fargs.toList z
  if out=0 then 0 else Complex.exp (actualOldShortAnalyticGroupedExponent432 Dan OG.w OG.selected
      (actualCorrectedShortAffineCurrentJan02 A Dcopy OG.selected localRows z)
      β out p.1 p.2)-1

/-- Actual original whole three-color MeanShort profile source
and one original numbered positive mean-square Mayer. -/
def actualIntrinsicMeanShortMayerJan02(p:H×InputRow F B)(Q:Packet)(z:A.used→ℝ):ℂ:=
  let direct:=actualCorrectedMeanShortDirectRowsJan02 p.1 p.2
  let Fargs:=actualCorrectedProfileFineArgsJan02 A.w active Q
  let Cargs:=actualCorrectedProfileCoarseArgsJan02 C.gaugeStep Q
  let localRows:=actualCorrectedShortLocalAffineRowsJan02 T cut sites r Tree A.w direct Fargs
  let root:=fromNativeSite (physicalAffineAnchor (OG.fine p.1) (OG.noise p.1) p.2)
  let out:=actualCorrectedShortAffineProfileJan02 A Dcopy OG.selected localRows
    V (actualCorrectedProfileAxialFrameJan02 V root) χout width active Cargs.toList Fargs.toList z
  if out=0 then 0 else Complex.exp (actualOldShortAnalyticMeanExponent432 OG.selected
    (actualCorrectedShortAffineMeanJan02 A Dcopy OG.selected localRows)
    β out p.1 p.2)-1

/-- Remaining explicit non-C options decode their literal
physical label to the exact local original eligible roster.
No outside optional membership or arbitrary ticket number. -/
def actualIntrinsicDefaultMayerJan02(p:Pr)(z:A.used→ℝ):Option ℂ:=by
  classical
  exact if hp:p∈actualOldOptionalDefaultRoster432 OG then
    some (actualCorrectedCurrentDefaultMayerJan02 S V T v Qcopy cut sites r A
      anchorsTag covered OV χowner cchart (fun p=>actualOldCurrentDefaultRawReads432 G X p)
      ⟨p,hp⟩ z)
  else none

def actualIntrinsicDetMayerJan02(p:Dlabel)(Q:Packet)(z:A.used→ℝ):Option ℂ:=by
  classical
  let AF:=actualExplicitSameTableFlatGramJan02 P V T v cut r dchart cfrozen χfrozen
  exact if hp:explicitDetEligible S sites r p then
    some (actualCorrectedCurrentDetMayerJan02 S V sites r A χout AF Q width ⟨p,hp⟩ z)
  else none

def actualIntrinsicHaarMayerJan02(p:Link N.val)(Q:Packet)(z:A.used→ℝ):Option ℂ:=by
  classical
  exact if hp:p∈Rhaar then
    some (actualCorrectedCurrentHaarMayerJan02 S V T v Qcopy cut sites r A anchorsTag covered
      χout Q width ⟨p,hp⟩ z)
  else none

def actualIntrinsicFineTailMayerJan02(p:H×F×(ActualOldNativeEllColumn432×ActualOldNativeEllColumn432))
    (z:A.used→ℝ):Option ℂ:=by
  classical
  exact if hp:actualOldNativeEllTail432 cut p.2.2.1 p.2.2.2 then
    let R:Finset (Link N.val):=(actualOldNativeEllPairRead432 v.t v.rsel p.2.1
      p.2.2.1 p.2.2.2).image (actualOldOrdinarySignedNativeStored432 C.cutF p.1)
    some (actualCorrectedCurrentFineTailMayerJan02 S v cut sites r A χowner cchart β R
      (p.1,p.2.1,⟨p.2.2,hp⟩) z)
  else none

def actualIntrinsicCoarseTailMayerJan02(p:H×Cc×(ActualOldNativeEllColumn432×ActualOldNativeEllColumn432)):
    Option ℂ:=by
  classical
  exact if hp:actualOldNativeEllTail432 (cut/C.gaugeStep.L) p.2.2.1 p.2.2.2 then
    some (actualCorrectedCurrentCoarseTailMayerJan02 S V v cut β (p.1,p.2.1,⟨p.2.2,hp⟩))
  else none

variable {K2 K3 K4 Ratio:Type}[DecidableEq K2][DecidableEq K3][DecidableEq K4]
local notation "CKey"=>K2⊕(K3⊕K4)
local notation "Ticket"=>ExplicitGaugeOptionalTicket Pr (H×RawRow F B Cc Ccpl)
  (H×InputRow F B) Dlabel (Link N.val)
  (H×F×(ActualOldNativeEllColumn432×ActualOldNativeEllColumn432))
  (H×Cc×(ActualOldNativeEllColumn432×ActualOldNativeEllColumn432)) K2 K3 K4 Ratio
/-- Exact non-C negative mandatory-complement query on the
literal physical intrinsic ticket code. This is computed
before any numeric value or local proof-subtype is selected. -/
def actualIntrinsicCurrentNonCNearSitesJan02(p:Ticket):Finset (NativeSite M.val):=
  match p with
  | .default q=>actualIntrinsicDefaultNearSitesJan02 (M:=M) r OG q
  | .rawShort q=>actualIntrinsicRawShortNearSitesJan02 (M:=M) r OG q
  | .meanShort q=>actualIntrinsicMeanShortNearSitesJan02 (M:=M) r OG q
  | .determinant q=>actualIntrinsicDetNearSitesJan02 (N:=N)(M:=M) C.gaugeStep.L r q
  | .haar q=>actualIntrinsicHaarNearSitesJan02 (N:=N)(M:=M) C.gaugeStep.L r q
  | _=>∅
/-- Exact one typed reverse incidence; original current raw,
profile/active and numerical legality remain in their own
actual registered local source. -/
def actualIntrinsicCurrentNonCNearSeedLabelsJan02(p:Ticket):Finset RawSeed:=
  actualCReverseSeedLabels X C.gaugeStep.L id
    (actualIntrinsicCurrentNonCNearSitesJan02 S V T v cut Qcopy q r KPacking Klocal p)

def actualIntrinsicCurrentNonCNearHeldJan02(p:Ticket):Finset (Link M.val):=
  (actualIntrinsicCurrentNonCNearSitesJan02 S V T v cut Qcopy q r KPacking Klocal p).biUnion
    (fun y=>actualOldIncomingFlagCompleteReads432 (fromNativeSite y))

variable (Cj:ℝ)(record:CKey→ActualCScalarRecord N)
variable (declared:(q:CKey)→ActualCDeclaredGeometry A.cut (record q))
variable (extra:ActualCExtraShortRead (M:=M) C.gaugeStep.L r Cj A.cut record declared)
variable (hull:CKey→ActualOldOccupiedShortAxialHull432 N M)
variable (complete:∀q i,(A.w.loc i).1∈(declared q).rawReads→i∈A.used)
variable (χhard:Link N.val→ℝ→ℝ)

/-- The actual current ticket value on the canonical local
chart. Q is its actual registered numeric/profile packet
from original physical source closure. Underlying original
local eligibility is checked again, C short selector is
recomputed on exact canonical actual seed geometry, and
ratio is the genuine identity in this nonratio product only.
No outside global index, no whole aggregate numerical weight. -/
def actualIntrinsicPhysicalNonratioJan02(p:Ticket)(Q:Packet)(z:A.used→ℝ):Option ℂ:=by
  classical
  let cWorker:=actualIntrinsicCMayerJan02 A C.gaugeStep.L r Cj record declared extra
    Tree sites hull complete V v β χhard χout CL dout
  exact match p with
  | .default q0=>actualIntrinsicDefaultMayerJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
       raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b j0 β χowner rho δ W cchart q0 z
  | .rawShort q0=>if q0∈Rraw then
      some (actualIntrinsicRawShortMayerJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
        raw colored y hy KPacking Klocal axialDecode member decode δF δQ β χout CL dout q0 Q z)
      else none
  | .meanShort q0=>if q0∈Rmean then
      some (actualIntrinsicMeanShortMayerJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
        raw colored y hy KPacking Klocal β χout CL dout q0 Q z)
      else none
  | .determinant q0=>actualIntrinsicDetMayerJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
        raw colored y hy χout CL dout q0 Q z
  | .haar q0=>actualIntrinsicHaarMayerJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
        raw colored y hy KPacking Klocal χout CL dout q0 Q z
  | .fineTail q0=>actualIntrinsicFineTailMayerJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
        raw colored y hy β χowner cchart q0 z
  | .coarseTail q0=>actualIntrinsicCoarseTailMayerJan02 S V v cut β q0
  | .loopC2 p b=>cWorker (.inl p) b z
  | .classicalC3 p b=>cWorker (.inr (.inl p)) b z
  | .classicalC4 p b=>cWorker (.inr (.inr p)) b z
  | .ratio _=>some 1


/-- Every original physical option's source-presence test is
independent of the actual numerical Used coordinate value.
A physical zero Mayer is some 0, never none. -/
theorem actualIntrinsicPhysicalNonratioPresenceJan02
    (p:Ticket)(Q:Packet)(z z':A.used→ℝ):
    (actualIntrinsicPhysicalNonratioJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
      raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b
      j0 β χowner rho δ W cchart χout CL dout Cj record declared extra hull complete χhard p Q z).isSome=
    (actualIntrinsicPhysicalNonratioJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
      raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b
      j0 β χowner rho δ W cchart χout CL dout Cj record declared extra hull complete χhard p Q z').isSome:=by
  classical
  cases p <;>
    simp only [actualIntrinsicPhysicalNonratioJan02,actualIntrinsicDefaultMayerJan02,
      actualIntrinsicDetMayerJan02,actualIntrinsicHaarMayerJan02,
      actualIntrinsicFineTailMayerJan02,actualIntrinsicCoarseTailMayerJan02] <;>
    first | rfl | apply actualIntrinsicCMayerPresenceJan02 | (split <;> rfl)


/-- Structural validity of every selected physical optional
worker is part of the actual local presence, independent
of numeric chart values. Do not treat a failed worker as
a genuinely zero Mayer. This is the single original product. -/
def actualIntrinsicOptionalProductDecodeJan02
    (tickets:List Ticket)(packet:Ticket→Packet)(z:A.used→ℝ):Option ℂ:=
  (tickets.mapM (fun p=>actualIntrinsicPhysicalNonratioJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
    raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b
    j0 β χowner rho δ W cchart χout CL dout Cj record declared extra hull complete χhard p (packet p) z)).map List.prod


section LiteralPacket
-- The actual original three classical cover key types; a
-- physical optional ticket keeps its numbered base source.
local notation "K2a"=>ActualOldLoopC2CoverKey432 N×ActualStationaryHChannel
local notation "K3a"=>ActualClassicalC3CoverKey432 N×ActualStationaryHChannel
local notation "K4a"=>ActualClassicalC4CoverKey432 N×ActualStationaryHChannel
local notation "PhysicalTicket"=>ExplicitGaugeOptionalTicket Pr (H×RawRow F B Cc Ccpl)
  (H×InputRow F B) Dlabel (Link N.val)
  (H×F×(ActualOldNativeEllColumn432×ActualOldNativeEllColumn432))
  (H×Cc×(ActualOldNativeEllColumn432×ActualOldNativeEllColumn432)) K2a K3a K4a Ratio
local notation "NativeTicket"=>ExplicitGaugeOptionalTicket (actualOldOptionalDefaultRoster432 OG)
  Rraw Rmean Dkeep Rhaar (H×F×QF) (H×Cc×QC) K2a K3a K4a PEmpty
variable (stages:{ls:List ActualOldLoopStage432//ls.map ActualOldLoopStage432.classical=S.before})
variable (pot:H→Cc→Finset B)

/-- Decode physical label into its exact original native
local eligible subtype. Ratio already has its own literal
physical endpoint source and never goes through this worker. -/
def actualIntrinsicPhysicalNativeTicketJan02(p:PhysicalTicket):Option NativeTicket:=by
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
  | .ratio _=>none

local notation "lab0"=>(⟨PEmpty.elim,fun a=>PEmpty.elim a⟩:PEmpty↪RatioLabel (Link N.val×Fin 3) Act)
local notation "w0"=>actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r Tree

/-- Actual original structural numeric dispatcher, no
arbitrary profile packet input; ratio has empty type here
because its actual physical label receiver is separate. -/
def actualIntrinsicNativeNumericPacketJan02(p:NativeTicket):Packet:=
  actualExplicitMasterOptionalNumericPacketJan02
    (S:=S)(V:=V)(T:=T)(v:=v)(Qcopy:=Qcopy)(cut:=cut)(sites:=sites)(r:=r)
    (axialDecode:=axialDecode)(member:=member)(decode:=decode)(δF:=δF)(δQ:=δQ)(Cn:=Cn)
    (anchorsTag:=anchorsTag)(covered:=covered)(lab:=lab0)(stages:=stages)(pot:=pot) p

/-- Same original complete one-shot profile base closure.
Matrix-only columns remain column reads, not new explicit Z. -/
def actualIntrinsicProfileBaseJan02(Q:Packet):Packet:=
  (actualCorrectedProfileFineColumnsJan02 w0 active Q).toList.foldl
    (fun acc c=>
      let D:=actualOldAffinePaddedColumnFullCurrent432 T cut sites r Tree C.cutC w0 v.tc v.rsel c
      actualOldCurrentReadPacketUnion432 acc {D with z:=∅}) Q

/-- True original MeanShort full three-color source profile
packet. Each individual selected row retains one coefficient. -/
def actualIntrinsicNativeMeanPacketJan02(p:Rmean):Packet:=
  ((Finset.univ:Finset Rmean).filter
    (fun t=>t.val∈actualCorrectedMeanShortDirectRowsJan02 p.val.1 p.val.2)).toList.foldl
      (fun acc t=>actualOldCurrentReadPacketUnion432 acc
        (actualIntrinsicNativeNumericPacketJan02 S V T v cut Qcopy q r KPacking Klocal
          axialDecode member decode δF δQ stages pot (.meanShort t))) {}

def actualIntrinsicPhysicalProfilePacketJan02(p:PhysicalTicket):Option Packet:=do
  let t←actualIntrinsicPhysicalNativeTicketJan02 S V T v cut Qcopy q r KPacking Klocal p
  let Q:=match t with
    | .meanShort t=>actualIntrinsicNativeMeanPacketJan02 S V T v cut Qcopy q r KPacking Klocal
        axialDecode member decode δF δQ stages pot t
    | _=>actualIntrinsicNativeNumericPacketJan02 S V T v cut Qcopy q r KPacking Klocal
        axialDecode member decode δF δQ stages pot t
  pure (actualIntrinsicProfileBaseJan02 S V T v cut Qcopy q r Q)


/-- Literal original numbered C records from same chronological
loop and classical history, never selected by numerical value. -/
def actualIntrinsicPhysicalCRecordJan02:
    K2a⊕(K3a⊕K4a)→ActualCScalarRecord N
  | .inl q=>.inl (explicitLoopRecord S stages q)
  | .inr (.inl q)=>.inr (.inl (explicitC3Record S q))
  | .inr (.inr q)=>.inr (.inr (explicitC4Record S q))

local notation "record0"=>actualIntrinsicPhysicalCRecordJan02 S stages
variable (declared0:(q:K2a⊕(K3a⊕K4a))→ActualCDeclaredGeometry A.cut (record0 q))
variable (extra0:ActualCExtraShortRead (M:=M) C.gaugeStep.L r Cj A.cut record0 declared0)
variable (hull0:K2a⊕(K3a⊕K4a)→ActualOldOccupiedShortAxialHull432 N M)
variable (complete0:∀q i,(A.w.loc i).1∈(declared0 q).rawReads→i∈A.used)

/-- Final direct actual optional physical numeric receiver.
All original numeric/profile packets regenerated by literal
typed source; no external packet or selected index in its
numerical call. The physical C record/declared hull and
complete Used are the immutable original source receipts. -/
def actualIntrinsicPhysicalOptionalMayerJan02(p:PhysicalTicket)(z:A.used→ℝ):Option ℂ:=
  match p with
  | .ratio _=>some 1
  | _=>do
    let Q←actualIntrinsicPhysicalProfilePacketJan02 S V T v cut Qcopy q r KPacking Klocal
      axialDecode member decode δF δQ stages pot p
    actualIntrinsicPhysicalNonratioJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
      raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b
      j0 β χowner rho δ W cchart χout CL dout Cj record0 declared0 extra0 hull0 complete0 χhard p Q z


private theorem actualOptionalBindPresence {X Y:Type}(o:Option X)(f g:X→Option Y)
    (h:∀x,(f x).isSome=(g x).isSome):(o.bind f).isSome=(o.bind g).isSome:=by
  cases o with
  | none=>rfl
  | some x=>exact h x

/-- Literal actual local physical ticket presence can be
checked before choosing a numerical Gaussian variable.
Profile packet lookup is the same structural Option, and
all original numerical workers preserve its presence. -/
theorem actualIntrinsicPhysicalOptionalPresenceJan02(p:PhysicalTicket)(z z':A.used→ℝ):
    (actualIntrinsicPhysicalOptionalMayerJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
      raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b
      j0 β χowner rho δ W cchart χout CL dout Cj stages pot declared0 extra0 hull0 complete0 χhard p z).isSome=
    (actualIntrinsicPhysicalOptionalMayerJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
      raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b
      j0 β χowner rho δ W cchart χout CL dout Cj stages pot declared0 extra0 hull0 complete0 χhard p z').isSome:=by
  classical
  cases p <;> simp only [actualIntrinsicPhysicalOptionalMayerJan02]
  all_goals try rfl
  all_goals
    apply actualOptionalBindPresence
    intro Q
    apply actualIntrinsicPhysicalNonratioPresenceJan02

end LiteralPacket

end
end Step17Source.Occupied.Marked
