import B7ActualOldChronologicalOneUsedPrior432
import B7ActualOldChronologicalOneUsedOwnerValues432
import B7ActualOldNativeCoarseSelectedPost432
import ActualOldReverseLocalOwnerLiveSelectedGroupCost432
import B7ActualOldOneUsedRatio432
import B7ActualOldGammaOptionalScalarPartition432
import ActualOldCurrentOptionalUnitPrior432
import B7ActualOldGammaFullOwnerRoster432
import ActualOldReverseLocalOwnerScalarPrice432

/-! Original OLD one-cs numerical observer with exact disjoint
current optional scalar partition and actual ordered
selected ratio values on a single actual
chronological selected chart. This is literal current gauge
owner values + current measured Wick/graph/closed scalar,
prior actual emitted E/K at raw U, and the actual selected
component's role order, native path labels and first divisor.
Current true physical region-word roster, actual owner profile/
nonratio optional numerical source/rare/score, prior completed emitter, guard/price receipts
remain literal physical inputs; no independent numerical Q,
post graph, mean, covariance or coefficient bank. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualRepairReferenceCell851
open scoped BigOperators Matrix
variable {N M:ℕ+}{J I Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C" => S.source.measured.template.common
local notation "Tree" => actualOldMeasuredPhysicalTree432 S
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)
variable (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
  (fun _=>(1:ℝ)/(C.gaugeStep.L:ℝ)^(4*C.gaugeStep.J))≠0)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)

variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Used" => actualOldChronologicalComponentUsed432 S sites r Sraw Zreads
local notation "A" => actualOldChronologicalOneUsedChart432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy
section Occupied
variable {FineCell CoarseCell:Type}
variable (gf:Site N.val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=N.val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(Used→ℝ)→FineCell→Site N.val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)
variable (readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (ω:ℂ)


local notation "B" => actualOldChronologicalOneUsedOccupied432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy gf gc CF CC fitF fitC
  aF aC d0 χ readVs ω
local notation "m" => S.source.measured
open OriginalActualCompletePathMatrix948
open OriginalActualThreeListArgumentMatrices948
open XuGap.NativeSchwartz XuGap.ActualOrdinaryProjectedComponentWindow851
open XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualGeneratedOwnerData851
  XuGap.ActualExteriorCoefficientRead851 XuGap.ActualMicroscopicRowsU01
open MeasureTheory

local notation "NS" => XuGap.ActualFiniteSU2OverlapU01.Slot M.val
local notation "PS" => Paper.ActualAuthorGeneratedExteriorRead432.Slot M
variable (idG:ActualHeldPhysicalPathIdentity (fun z=>(B z).graph) 0)
variable (keepG:∀i j,Finset ((B 0).graph.Path i j))

variable (keepRi:Finset (ActualFirstStationaryScalarRootKey m.incIn))
variable (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
variable (keepRo:Finset (ActualFirstStationaryScalarRootKey m.incOut))
variable (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
variable (keepLog:∀z,Finset (ActualOrdinaryCompressionLogKey (B z)))
variable (Scl:(Used→ℝ)→PathMatrix PS PS)
variable (rCl:∀z i j,(Scl z).Path i j→List Read)
local notation "rX" => fun (_:Used→ℝ)=>C.spinReadX
local notation "rUs" => fun (_:Used→ℝ)=>C.spinReadC

variable (idS:ActualOldScalarHeldLabelIdentity432 B 0 C.spinStep C.cutF C.cutC C.gaugeHs
  m.gaugeOut m.σin m.σout m.incIn m.Rin m.incOut m.Rout C.a m.lo m.hi
  keepRi keepJi keepRo keepJo keepLog Scl rX rUs rCl)


local notation "D" => actualOldChronologicalOneUsedGraph432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy gf gc CF CC fitF fitC
  aF aC d0 χ readVs ω idG keepG
local notation "SL" => actualOldChronologicalOneUsedScalarFamily432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy gf gc CF CC fitF fitC
  aF aC d0 χ readVs ω keepRi keepJi keepRo keepJo keepLog Scl rCl idS
local notation "Dn" => actualOldNativeCoarseHeldPath432 M C.cutC D
local notation "Sn" => actualOldNativeCoarseHeldPath432 M C.cutC SL
variable (agree:(Used→ℝ)→Read→Prop)
variable (hW:∀z,ActualPhysicalWickReadAgreement432 (B 0).wick (B z).wick (agree z))
variable (keep:ActualOldPrimitiveFiniteSelection432 N M (B 0).wick)
local notation "W0" => actualOldChronologicalOneUsedResolvedBase432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy gf gc CF CC fitF fitC
  aF aC d0 χ readVs ω keep
local notation "Wz" => actualOldChronologicalOneUsedResolved432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy gf gc CF CC fitF fitC
  aF aC d0 χ readVs ω agree hW keep
local notation "RW" => actualOldChronologicalOneUsedResolvedRead432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy gf gc CF CC fitF fitC
  aF aC d0 χ readVs ω agree hW keep

variable {Q E K Optional Mark PriorRead:Type}
  [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional][DecidableEq Seed]
  [Fintype Mark][LinearOrder Mark]
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder NS][LinearOrder (SignedSlot NS)]
variable [DecidableEq NS]
local instance : Fintype (ActualPostGraphKey Dn.shape):=by
  letI:∀i j:NS,Fintype (Dn.shape.Path i j):=Dn.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey Sn.shape):=by
  letI:∀i:NS,Fintype (Sn.shape.Path i i):=fun i=>Sn.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Dn.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey Sn.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey Dn.shape Sn.shape E→ℕ)
variable (P:Config N.val→ActualOldEmittedPhysicalRoleSource432 (N:=N)
  (Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=PriorRead))
local notation "Prior" => fun z:Used→ℝ=>actualOldEmittedNextCurrentOptionalUnitPrior432 Dn.shape Sn.shape
  mult (P (A.rawNative z))
local notation "Owner" => originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
local notation "Bset" => actualOldGlobalFullOwnerRoster432 sites r
variable (Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read0:Key→ActualOrdinaryDecoratedRead N.val M.val)
local notation "read" => actualOldGlobalOwnerDecoratedGraphRead432 sites r mult Kset O C.cutF read0
variable (c:ActualPhysicalComponent N M C.gaugeStep.L C.cutF Bank read)
variable (selected:ActualOldOrderedComponentKeys432 Dn.shape Sn.shape mult Bset Kset O
  N M C.gaugeStep.L C.cutF read c)
local notation "OwnersΓ" => actualOldGammaFullOwners432 sites r mult Kset O C.gaugeStep.L C.cutF read0 c
local notation "Roles" => actualOldComponentInheritedRoles432 Dn.shape Sn.shape mult Bset Kset O
  N M C.gaugeStep.L C.cutF read c selected
local notation "Vg" => actualOldNativeCoarseSelectedPostValue432 M C.cutC D SL mult C.gaugeStep.L
  C.cutF Bset Kset O read c
local notation "Div" => actualOldNativeCoarseSelectedFirstDivisor432 M C.cutC D SL mult C.gaugeStep.L
  C.cutF Bset Kset O read c
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Used→ℝ))
variable (allowed:ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw)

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


local notation "OG" => actualOldReverseHeldTrueOwnerGeometry432 T C.gaugeHs C.row v C.cutC hnz cut sites r Tree anchorsTag covered
variable (j0:ℝ)(β:ℂ)(Aflat:Matrix (Link N.val×Fin 3) (Link N.val×Fin 3) ℝ)
variable (χowner rho:ℝ→ℝ)(δ W cchart:ℝ)
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable (bad:(Used→ℝ)→Site N.val→Bool)(rlink:(Used→ℝ)→Link N.val→ℝ)


local notation "OV" => actualOldChronologicalOneUsedOwnerValues432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy axialDecode member decode δF δQ Cn hδ
  a b j0 β Aflat χowner rho δ W cchart Sf Sn covered bad rlink

variable {γ:Type}[Fintype γ]
variable (lab:γ↪RatioLabel (Link N.val×Fin 3) Act)
variable (hEnds:∀k i,i∈ratioEndpoints (lab k)→i∈Used)
local notation "Ratio" => actualOldOneUsedRatioMayer432 A C.gaugeStep.L r lab hEnds β
variable (ratioKey:γ↪Optional)
variable (hR:∀k,ratioKey k∈actualOldGammaCurrentOptional432 sites r mult Kset O C.gaugeStep.L C.cutF read0 c)
variable (current:Optional→(Used→ℝ)→ℂ)(extra score:(Used→ℝ)→ℂ)
local notation "Base" => actualOldGammaNonRatioBase432 sites r mult Kset O C.gaugeStep.L
  C.cutF read0 c ratioKey current extra

/-- Both existing ratio labels and actual numerical current
optional values are bound to the exact selected key.
The original optional coefficient product is represented
once by Ratio × Base (with its separate actual extra).
This is the explicit equality receipt missing from the
earlier raw-group source. -/
theorem actualOldChronologicalOptionalOneCharge432
    (hRatio:∀k z,current (ratioKey k) z=Ratio k z)(z:Used→ℝ):
    (∏q∈actualOldGammaCurrentOptional432 sites r mult Kset O C.gaugeStep.L C.cutF read0 c,current q z)*
      extra z=(∏k:γ,Ratio k z)*Base z:=by
  rw [actualOldGammaOptionalProduct432 sites r mult Kset O C.gaugeStep.L C.cutF read0 c
    ratioKey hR current z]
  unfold actualOldGammaNonRatioBase432
  simp_rw [hRatio]
  ring
variable (I0:Finset Mark)(cs0:List (Finset Mark×Finset Mark))(odd:Mark→Bool)

/-- This is the one USED numerical observer, not yet the full
outer-integrated Γ. Actual selected component and all physical
current rows are computed on the same z; inherited prior reads
raw U, native graph/trace selected only once, original divisor
once, literal local selected owner scalar multiplies only the whole
B tickets of Γ (global A unchanged), moving H1 once. The selected ratio value is the actual full
Gram and true own-window chain (not an independent function).
The outer tag/frozen/repair reference must still average this
complete observer BEFORE the second log. -/
def actualOldChronologicalOneUsedRawGroupUnitOptional432(out:Finset (SignedSlot NS)):ℂ:=
  actualOldLaterSelectedGroupRaw432 Dn.shape Sn.shape mult Roles Prior W0 Wz agree
    (fun z=>(RW z).physicalOpen) (fun z=>(RW z).physicalPair) Lw allowed
    A.w A.rows Sraw Zreads I0 cs0 odd y β Div Vg id
    (actualOldReverseLocalOwnerScalarWeight432 OG OV OwnersΓ β Ratio Base score) out

end Occupied
end Step17Source.Occupied.Marked
