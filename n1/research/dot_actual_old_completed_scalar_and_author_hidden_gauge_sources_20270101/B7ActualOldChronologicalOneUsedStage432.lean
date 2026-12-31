import B7ActualOldOneForestSelectedPhysicalChart432
import B7ActualOldComponentExplicitUsedMarginal432
import B7ActualOldMeasuredSameXTrialFlatWaveSplit432
import ActualOldReverseHeldRawPredictorSource432
import ActualOldLaterResolvedWickCommonRead432

/-! Original OLD ordinary one-component chart with exact physical
shared chronological rows and tree. The complete raw/explicit-Z read
union determines Used before evaluating any coefficient. Both the
actual moving gauge-owner input and occupied trial-flat bundle use
this one chart, one actual raw field, one output V and one prior.
True original complete read roster, selected tags/guard source and
corrected T/M/N remain required. Source only. -/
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
variable (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
  (fun _=>(1:ℝ)/(C.gaugeStep.L:ℝ)^(4*C.gaugeStep.J))≠0)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act" => ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "w0" => actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r Tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)

/-- The one physical coordinate set includes every explicit Z
operand as well as all active colors of actual queried raw links. -/
def actualOldChronologicalComponentUsed432:Finset Act :=
  actualOldComponentCoordinates432 w0 Sraw Zreads
local notation "Used" => actualOldChronologicalComponentUsed432 S sites r Sraw Zreads
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)

def actualOldChronologicalOneUsedChart432:
  ActualOrdinaryHeldPhysicalCoordinates N Act (ActualOldAllChannelInputRow432 N M):=
  actualOldWilsonChronologicalOneForestChart432 S V T v hnz cut sites r
    UF dchart cfrozen χfrozen Used unused y hy

local notation "A" => actualOldChronologicalOneUsedChart432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy

theorem actualOldChronologicalOneUsedChart_eq432:
    A.used=actualOldComponentCoordinates432 A.w Sraw Zreads:=rfl

/-- This is the same current raw tagged predictor Q as the
original moving owner source, NOT T's copied reference Q. -/
variable (Qraw:(Used→ℝ)→Config M.val)
def actualOldChronologicalOneUsedMoving432 (z:Used→ℝ)(h:ActualFirstSignedChannel432) :=
  actualOldReverseHeldMovingInput432 A C.gaugeHs C.gaugeStep C.row v V C.cutC Qraw cut z h

section TaggedMoving
open XuGap.ActualOldReverseRawTaggedPredictor432
variable {Patch Order TagA TagB Box Edge Face:Type*}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=N.val)(m:=M.val)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:G.δQ≤1)

/-- Actual populated predictor branch, not an independent Qraw.
G is the true same registered geometry T's source, with the
complete original tag and eligibility receipt. Its raw predictor
and likelihood are evaluated on the SAME held raw field. -/
def actualOldChronologicalOneUsedTaggedMoving432 (z:Used→ℝ)(h:ActualFirstSignedChannel432) :=
  actualOldReverseHeldTaggedMovingInput432 G A a b hδ C.gaugeHs C.gaugeStep C.row v V
    C.cutC cut z h

def actualOldChronologicalOneUsedLikelihood432 (z:Used→ℝ) :=
  actualOldReverseHeldRawLikelihood432 G A a b z

end TaggedMoving

section Occupied
variable {FineCell CoarseCell:Type}
variable (gf:Site N.val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=N.val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(Used→ℝ)→FineCell→Site N.val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)
variable (readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (ω:ℂ)(z:Used→ℝ)

/-- Exact identical raw held field A.rawNative z on the same
selected stage, and independent original fine repaired reference
on that field. Original scalar flat omega extraction occurs once. -/
def actualOldChronologicalOneUsedOccupied432:
    ActualOrdinaryCumulativeHeldBundle N M Read :=
  actualMeasuredOldOrdinaryTrialFlatExtracted432 A S.source.measured.template rfl
    V gf gc CF CC fitF fitC aF aC d0 χ readVs S.source.measured.incOut ω z

/-- Exact same physical current nine primitive banks on one
Used chart, with the fixed actual structural keep at z=0 and
actual read agreement on the complete physical arguments.
Agreement means equal READ values, not equality of arbitrary
z and z0 coefficients. Full physical read coverage remains a
separate literal source premise. -/
local notation "B" => actualOldChronologicalOneUsedOccupied432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy gf gc CF CC fitF fitC
  aF aC d0 χ readVs ω
variable (agree:(Used→ℝ)→Read→Prop)
variable (hW:∀z,ActualPhysicalWickReadAgreement432 (B 0).wick (B z).wick (agree z))
variable (keep:ActualOldPrimitiveFiniteSelection432 N M (B 0).wick)

def actualOldChronologicalOneUsedResolvedBase432:ActualOldResolvedWick432 N M Read:=
  actualOldResolveWick432 N M C.spinStep.L C.cutF C.cutC (B 0).wick keep

def actualOldChronologicalOneUsedResolved432 (z:Used→ℝ):ActualOldResolvedWick432 N M Read:=
  actualOldResolveWickOnChart432 C.spinStep.L C.cutF C.cutC (hW z) keep

def actualOldChronologicalOneUsedResolvedRead432 (z:Used→ℝ):
    ActualOldResolvedWickReadAgreement432
      (actualOldChronologicalOneUsedResolvedBase432 S V T v hnz cut sites r Sraw Zreads
        UF dchart cfrozen χfrozen unused y hy gf gc CF CC fitF fitC aF aC d0 χ readVs ω keep)
      (actualOldChronologicalOneUsedResolved432 S V T v hnz cut sites r Sraw Zreads
        UF dchart cfrozen χfrozen unused y hy gf gc CF CC fitF fitC aF aC d0 χ readVs ω agree hW keep z)
      (agree z):=
  actualOldResolveWickOnChartReadAgreement432 C.spinStep.L C.cutF C.cutC (hW z) keep

end Occupied
end Step17Source.Occupied.Marked
