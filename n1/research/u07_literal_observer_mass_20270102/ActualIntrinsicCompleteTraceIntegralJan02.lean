import ActualIntrinsicOptionalNonratioNumericsJan02
import ActualIntrinsicPhysicalRatioDecodeJan02
import ActualIntrinsicPhysicalAssignedJan02
import ActualIntrinsicAssignedTraceDecodeJan02
import ActualIntrinsicPriorGuardDecodeJan02
import ActualIntrinsicSeedOwnerQueryJan02

/-! Complete local original trace receiver on one canonical
physical chart: literal mandatory, physical ratio, optional
dispatch, ordered rare prefix and original assigned coefficient.
No arbitrary aggregate numerical local source. The actual
static role, guard, word/path and presence producer must
supply the explicit original source receipts below. -/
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


local notation "Col"=>Link N.val×Fin 3
local notation "K2"=>ActualOldLoopC2CoverKey432 N×ActualStationaryHChannel
local notation "K3"=>ActualClassicalC3CoverKey432 N×ActualStationaryHChannel
local notation "K4"=>ActualClassicalC4CoverKey432 N×ActualStationaryHChannel
local notation "CKey"=>K2⊕(K3⊕K4)
local notation "Ticket"=>ExplicitGaugeOptionalTicket Pr (H×RawRow F B Cc Ccpl)
  (H×InputRow F B) Dlabel (Link N.val)
  (H×F×(ActualOldNativeEllColumn432×ActualOldNativeEllColumn432))
  (H×Cc×(ActualOldNativeEllColumn432×ActualOldNativeEllColumn432)) K2 K3 K4 (RatioLabel Col Col)
local instance : DecidableEq Ticket:=Classical.decEq _
local instance : DecidableEq (RatioLabel Col Col):=Classical.decEq _
variable (opt:Finset Ticket)
def actualIntrinsicLocalPhysicalRatioRosterJan02:Finset (RatioLabel Col Col):=
  (opt.toList.filterMap (fun k=>match k with | .ratio p=>some p | _=>none)).toFinset
local notation "Rratio"=>actualIntrinsicLocalPhysicalRatioRosterJan02 opt
variable (hEnd:∀p:Rratio,∀c∈ratioEndpoints p.val,c∈Set.range (actualOldRatioUsedLoc432 A))
variable (stages:{ls:List ActualOldLoopStage432//ls.map ActualOldLoopStage432.classical=S.before})
variable (pot:H→Cc→Finset B)(Cj:ℝ)
local notation "record"=>actualIntrinsicPhysicalCRecordJan02 S stages
variable (declared:(q:CKey)→ActualCDeclaredGeometry A.cut (record q))
variable (extra:ActualCExtraShortRead (M:=M) C.gaugeStep.L r Cj A.cut record declared)
variable (hull:CKey→ActualOldOccupiedShortAxialHull432 N M)
variable (χhard:Link N.val→ℝ→ℝ)
local notation "OptVal"=>actualIntrinsicPhysicalOptionalMayerJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
  raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b j0 β χowner rho δ W cchart
  χout CL dout Cj stages pot declared extra hull χhard
/-- The actual optional source existence test is one finite
structural check before integration. It need not quantify
over all numerical Used variables as an independent
analytic source hypothesis. Same chart physical zero is
used only as a dummy evaluation of the Option constructor;
a genuinely zero value is still present. -/
theorem actualIntrinsicOptionalRosterPresenceFromZeroJan02
    (h0:∀p:opt,(OptVal p.val 0).isSome):∀p:opt,∀z,(OptVal p.val z).isSome:=by
  intro p z
  have h:=actualIntrinsicPhysicalOptionalPresenceJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
    raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b j0 β χowner rho δ W cchart
    χout CL dout Cj stages pot declared extra hull χhard p.val z 0
  rw [h]
  exact h0 p
variable (hOpt:∀p:opt,∀z,(OptVal p.val z).isSome)
/-- Literal physical optional factors from original direct
decoder, never select numeric zero on missing source.
Ratio returns its original unit in this product only. -/
def actualIntrinsicCompleteOptionalProductJan02(z:A.used→ℝ):ℂ:=
  ∏p:opt,(OptVal p.val z).get (hOpt p z)

variable (χrare:Link N.val→ℝ→ℝ)

-- Actual original numerical assigned source. Path families of the
-- actual physical common W/D/SL maps and genuine selected original
-- region words are supplied by the same local structural decoder.
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
local notation "NS"=>Slot M.val
local notation "FS"=>Slot N.val
local notation "Read0"=>OldPhysicalRead (N:=N)(M:=M)
local notation "Out"=>SignedSlot NS
variable {E Mark Q PriorRead:Type}
 [Fintype E][DecidableEq E][Fintype Mark][LinearOrder Mark]
 [LinearOrder FS][LinearOrder (SignedSlot FS)][LinearOrder NS][LinearOrder Out][DecidableEq NS]
variable (D SLog:ActualHeldPathFamily (A.used→ℝ) NS NS)
local notation "DP"=>D.shape
local notation "SP"=>SLog.shape
local instance : Fintype (ActualPostGraphKey DP):=by
  letI:∀i j:NS,Fintype (DP.Path i j):=DP.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SP):=by
  letI:∀i:NS,Fintype (SP.Path i i):=fun i=>SP.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey DP):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SP):=Classical.decEq _
local notation "Exp"=>ActualStageExponentKey DP SP E
local notation "TraceKey"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(Exp×ℕ)))
local notation "Bs"=>Finset (SignedSlot FS)
variable (rows:List (TraceKey×List (Option (TraceKey×Bs×Finset Mark))))
local notation "mult"=>actualIntrinsicLocalMultiplicityJan02 D SLog (rows.map Prod.fst)
local notation "Guard"=>ActualExplicitLocalGuardTraceJan02 (Site N.val) (Link N.val)

structure ActualIntrinsicCompleteRareRowJan02 where
  key:TraceKey
  guard:Guard
  variant:Option (Bool×Option ℕ)
  defaultRepresentative:Option ℕ
variable (rareRows:List (ActualIntrinsicCompleteRareRowJan02 (K:=K) D SLog))

def actualIntrinsicRareDefaultKeyJan02(k:TraceKey):Option Pr:=
  match k with
  | .inr (.inr (.inl (some (.default p))))=>some p
  | _=>none

def actualIntrinsicCompleteRareDecodeJan02:
    Option (List (Option (Σargs:List (Link N.val),Fin args.length))):=
  rareRows.mapM (fun p=>actualIntrinsicCanonicalDefaultRareJan02 S V T v cut Qcopy q r
    axialDecode member decode δF δQ p.guard p.variant
    (actualIntrinsicRareDefaultKeyJan02 D SLog p.key) p.defaultRepresentative)
variable (hRare:(actualIntrinsicCompleteRareDecodeJan02 S V T v cut Qcopy q r
  axialDecode member decode δF δQ D SLog rareRows).isSome)
local notation "rarePs"=>(actualIntrinsicCompleteRareDecodeJan02 S V T v cut Qcopy q r
  axialDecode member decode δF δQ D SLog rareRows).get hRare

/-- True immutable local key population. All primitive label
rosters are projections, not independent numerical selectors. -/
def actualIntrinsicLocalOwnersFromRowsJan02:Finset (Finset RawSeed):=
  ((rows.map Prod.fst).filterMap (fun k=>match k with | .inl o=>some o | _=>none)).toFinset
def actualIntrinsicLocalKFromRowsJan02:Finset K:=
  ((rows.map Prod.fst).filterMap (fun k=>match k with | .inr (.inl p)=>some p | _=>none)).toFinset
def actualIntrinsicLocalOptionalFromRowsJan02:Finset Ticket:=
  ((rows.map Prod.fst).filterMap (fun k=>match k with
    | .inr (.inr (.inl (some p)))=>some p | _=>none)).toFinset
local notation "Eguards"=>rareRows.filterMap (fun p=>match p.key with
  | .inr (.inr (.inr (.inl e,j)))=>some ((e,j),p.guard)
  | _=>none)
local notation "Kguards"=>rareRows.filterMap (fun p=>match p.key with
  | .inr (.inl k)=>some (k,p.guard)
  | _=>none)
variable (guardReceipt:ActualIntrinsicGuardDecodeReceiptJan02 A (fun e:E=>mult (.inl e)) Klocal Eguards Kguards)
local notation "Rguard"=>actualIntrinsicPriorGuardFromTraceJan02 A (fun e:E=>mult (.inl e)) Klocal Eguards Kguards guardReceipt
local notation "R"=>actualIntrinsicPriorGuardGeometryJan02 A (fun e:E=>mult (.inl e)) Klocal Rguard
variable (t:ℝ)(χint:Link N.val→ℝ→ℝ)
variable (margin:∀c z,R.remote c=true→
  actualOldOccupiedIntProduct432 A χint (R.Eint c) z≠0→
  actualOldOccupiedIncomingGood432 (A.rawNative z) t (R.ESupport c)=true∧
  actualOldOccupiedHardProduct432 A χhard (R.Ehard c) z=1)
variable (priorP:Config N.val→ActualOldEmittedPhysicalRoleSource432
  (N:=N)(Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))
variable (W0:ActualOldResolvedWick432 N M Read0)
local notation "OP"=>(actualOldResolvedOpen432 N M W0).bank
local notation "CP"=>(actualOldResolvedPair432 N M W0).bank
local notation "Label"=>ActualExplicitAbsoluteSlotLabelJan02 OP CP
variable (labels:List Label)
variable (hRaw:∀p∈labels,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s))
variable (hSend:∀p∈labels,∀j q,p.2=.inr (.inl ⟨j,q⟩)→∃v∈labels,v.1=j)
variable (words:List (ActualOldPricedNumberedWord432 FS Read0 (A.used→ℝ)))(z0:A.used→ℝ)
local notation "trDecode"=>actualIntrinsicAssignedTraceWithRegionsJan02 D SLog rows W0 labels hRaw hSend words z0
variable (hTr:trDecode.isSome)
local notation "tr"=>trDecode.get hTr
variable (Wphys:(A.used→ℝ)→ActualOldResolvedWick432 N M Read0)
variable (agree:(A.used→ℝ)→Read0→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (Wphys z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (Wphys z)).reads (agree z))
variable (odd:Mark→Bool)

/-- Actual complete original same-local chart integrand, before
the one signed Gaussian integration. Receiver for a
cross-primary physical coordinate replay: each factor is
the genuine explicit original source, not an arbitrary
aggregate coefficient. -/
def actualIntrinsicCompleteTraceWeightJan02(z:A.used→ℝ)(out:Finset Out):ℂ:=
    actualIntrinsicMandatoryOwnerFactorJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
      raw colored y hy ownerKeys KPacking Klocal axialDecode member decode δF δQ hδ a b
      j0 β χowner rho δ W cchart z *
    (∏p:Rratio,actualIntrinsicRatioMayerJan02 A C.gaugeStep.L r Rratio hEnd β p z) *
    actualIntrinsicCompleteOptionalProductJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
      raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b j0 β χowner rho δ W cchart
      χout CL dout opt stages pot Cj declared extra hull χhard hOpt z *
    (actualIntrinsicLocalRareJan02 A χrare rarePs z:ℂ) *
    actualIntrinsicPhysicalAssignedJan02 A D SLog mult Klocal Rguard t χhard χint margin priorP
      W0 tr words z0 Wphys agree ho hc odd out z

/-- Full original local trace numerical numerator integrated
in the original same normalized complex Gaussian. All four
primitive products directly use the original source workers.
No caller-supplied aggregate numerical owner/ratio/optional/
rare/assigned score appears here. -/
def actualIntrinsicCompleteLocalTraceIntegralJan02
    (_hOwners:ownerKeys=actualIntrinsicLocalOwnersFromRowsJan02 D SLog rows)
    (_hKlocal:Klocal=actualIntrinsicLocalKFromRowsJan02 D SLog rows)
    (_hOptRoster:opt=actualIntrinsicLocalOptionalFromRowsJan02 D SLog rows)
    (_hRareRows:rareRows.map ActualIntrinsicCompleteRareRowJan02.key=rows.map Prod.fst)
    (_hBad:actualIntrinsicBadPresenceJan02 q Bad)
    (_hOwnerPresence:actualIntrinsicCanonicalOwnerPresenceJan02 S V v cut Qcopy q r ownerKeys)
    (joinQuery:Finset RawSeed)
    (_hSeedBits:actualIntrinsicSeedYesJan02 q∩joinQuery=(ownerKeys.biUnion id)∩joinQuery)
    (_hKcompatible:actualExplicitOriginalKCompatibleJan02 KPacking Klocal q.fineYes):CoeffExt (Out:=Out):=
  actualIntrinsicTraceIntegralJan02 A y β (fun z out=>
    actualIntrinsicMandatoryOwnerFactorJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
      raw colored y hy ownerKeys KPacking Klocal axialDecode member decode δF δQ hδ a b
      j0 β χowner rho δ W cchart z *
    (∏p:Rratio,actualIntrinsicRatioMayerJan02 A C.gaugeStep.L r Rratio hEnd β p z) *
    actualIntrinsicCompleteOptionalProductJan02 S V T v cut Qcopy q r UF dchart cfrozen χfrozen
      raw colored y hy KPacking Klocal axialDecode member decode δF δQ hδ a b j0 β χowner rho δ W cchart
      χout CL dout opt stages pot Cj declared extra hull χhard hOpt z *
    (actualIntrinsicLocalRareJan02 A χrare rarePs z:ℂ) *
    actualIntrinsicPhysicalAssignedJan02 A D SLog mult Klocal Rguard t χhard χint margin priorP
      W0 tr words z0 Wphys agree ho hc odd out z)

/-- Deterministic Option coefficient on the exact original
canonical physical role source. All missing/invalid finite
labels are rejected by actual structural decoders. The
analytic protected prior guard is a genuine proved
source obligation for every decoded guard, never a
numeric-pruning condition. The event argument is to be
instantiated by actualIntrinsicCanonicalLocalPresentJan02
on the SAME decoded original static leaf and sample;
this receiver alone does not establish that equality.
No arbitrary local value function occurs here. -/
def actualIntrinsicCompleteLocalTraceOptionJan02
    (canonicalLocalEvent:Prop)(joinQuery:Finset RawSeed)
    (guardMargin:canonicalLocalEvent→∀G0:ActualIntrinsicGuardDecodeReceiptJan02 A (fun e:E=>mult (.inl e))
      Klocal Eguards Kguards,
      let Q0:=actualIntrinsicPriorGuardGeometryJan02 A (fun e:E=>mult (.inl e)) Klocal
        (actualIntrinsicPriorGuardFromTraceJan02 A (fun e:E=>mult (.inl e)) Klocal Eguards Kguards G0)
      ∀c z,Q0.remote c=true→actualOldOccupiedIntProduct432 A χint (Q0.Eint c) z≠0→
        actualOldOccupiedIncomingGood432 (A.rawNative z) t (Q0.ESupport c)=true∧
        actualOldOccupiedHardProduct432 A χhard (Q0.Ehard c) z=1):
    Option (CoeffExt (Out:=Out)):=by
  classical
  exact if hEvent:canonicalLocalEvent then
    if h0:ownerKeys=actualIntrinsicLocalOwnersFromRowsJan02 D SLog rows∧
        Klocal=actualIntrinsicLocalKFromRowsJan02 D SLog rows∧
        opt=actualIntrinsicLocalOptionalFromRowsJan02 D SLog rows∧
        rareRows.map ActualIntrinsicCompleteRareRowJan02.key=rows.map Prod.fst∧
        actualIntrinsicBadPresenceJan02 q Bad∧
        actualIntrinsicCanonicalOwnerPresenceJan02 S V v cut Qcopy q r ownerKeys∧
        actualIntrinsicSeedYesJan02 q∩joinQuery=(ownerKeys.biUnion id)∩joinQuery∧
        actualExplicitOriginalKCompatibleJan02 KPacking Klocal q.fineYes then
      if h1:∀p:Rratio,∀c∈ratioEndpoints p.val,c∈Set.range (actualOldRatioUsedLoc432 A) then
        if h2:∀p:opt,(OptVal p.val 0).isSome then
          if h3:(actualIntrinsicCompleteRareDecodeJan02 S V T v cut Qcopy q r
            axialDecode member decode δF δQ D SLog rareRows).isSome then
            if hRaw0:∀p∈labels,∃s,(p.1=.inr (.inl s))∨p.1=.inr (.inr s) then
              if hSend0:∀p∈labels,∀j q,p.2=.inr (.inl ⟨j,q⟩)→∃v∈labels,v.1=j then
                if h4:(actualIntrinsicAssignedTraceWithRegionsJan02 D SLog rows W0 labels
                  hRaw0 hSend0 words z0).isSome then
                  match actualIntrinsicGuardDecodeBuildJan02 A (fun e:E=>mult (.inl e))
                    Klocal Eguards Kguards with
                  | none=>none
                  | some G0=>
                    let O0:=actualIntrinsicOptionalRosterPresenceFromZeroJan02 S V T v cut Qcopy q r
                      UF dchart cfrozen χfrozen raw colored y hy KPacking Klocal axialDecode member decode
                      δF δQ hδ a b j0 β χowner rho δ W cchart χout CL dout opt stages pot Cj declared
                      extra hull χhard h2
                    some (actualIntrinsicCompleteLocalTraceIntegralJan02
                      S V T v cut Qcopy q r UF dchart cfrozen χfrozen raw colored y hy
                      ownerKeys KPacking Klocal axialDecode member decode δF δQ hδ a b
                      j0 β χowner rho δ W cchart χout CL dout opt h1 stages pot Cj declared extra hull
                      χhard O0 χrare D SLog rows rareRows h3 G0 t χint (guardMargin hEvent G0)
                      priorP W0 labels hRaw0 hSend0 words z0 h4 Wphys agree ho hc odd
                      h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2.1 h0.2.2.2.2.2.1
                      joinQuery h0.2.2.2.2.2.2.1 h0.2.2.2.2.2.2.2)
                else none
              else none
            else none
          else none
        else none
      else none
    else none
  else none

end
end Step17Source.Occupied.Marked
