import B7ActualOldChronologicalOneUsedStage432
import ActualFlagshipBareWilsonTopC3C4Initializer432
import B7ActualOldWilsonLoopChronological432

/-! Actual OLD incoming unscaled C2 from same fixed chronological Wilson loop history and raw held field; exact actual rectangle/tree/period proof remains required. -/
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


variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Used" => actualOldChronologicalComponentUsed432 S sites r Sraw Zreads
local notation "A" => actualOldChronologicalOneUsedChart432 S V T v hnz cut sites r
  Sraw Zreads UF dchart cfrozen χfrozen unused y hy

local notation "K2" => ActualOldLoopC2CoverKey432 N×ActualStationaryHChannel
variable (stages:{ls:List ActualOldLoopStage432//ls.map ActualOldLoopStage432.classical=S.source.before})

/-- Same already-registered old classical history, with admitted
ideal loop tree slices attached. loop is the complete previous
chronological coefficient, zero at the original Wilson top.
The history equality excludes an independently fitted loop. -/
def actualOldChronologicalPriorLoopRecord432(k:K2):ActualOldLoopC2Record432 N:=
  actualOldLoopPriorFromLifted432
    (actualOldWilsonLoopChronological432 S.source.topRow S.source.topMeshes stages.val).loop k

theorem actualOldChronologicalPriorLoopHistory432:
    (actualOldWilsonLoopChronological432 S.source.topRow S.source.topMeshes stages.val).classical=
      actualFlagshipBareRectWilsonChronological432 S.source.topRow S.source.topMeshes S.source.before:=by
  rw [actualOldWilsonLoopClassicalAgreement432,stages.property]

def actualOldChronologicalPriorLoopValue432(k:K2)(z:Used→ℝ):ℂ:=
  actualOldLoopC2Value432 (actualOldChronologicalPriorLoopRecord432 S stages k)
    (actualNativeFieldToPaper N C.cutF (A.rawNative z))

def actualOldChronologicalPriorLoopReads432(k:K2):List (ActualStationaryLink N):=
  actualOldLoopC2Reads432 (actualOldChronologicalPriorLoopRecord432 S stages k)

/-- Actual raw/failed/long loop alternative; no beta. -/
def actualOldChronologicalPriorLoopRawExponent432(good:Bool)(hard:ℝ)
    (k:K2)(z:Used→ℝ):ℂ:=
  if good then -(hard:ℂ)*actualOldChronologicalPriorLoopValue432 S V T v hnz
    cut sites r Sraw Zreads UF dchart cfrozen χfrozen unused y hy stages k z else 0

/-- Actual protected short loop alternative; Taylor quadratic
grade2 and remaining grade3 inside the ONE Mayer. -/
def actualOldChronologicalPriorLoopShortExponent432(outer:ℝ)
    (k:K2)(z:Used→ℝ):ℂ:=
  if outer=0 then 0 else -(outer:ℂ)*actualOldChronologicalPriorLoopValue432 S V T v hnz
    cut sites r Sraw Zreads UF dchart cfrozen χfrozen unused y hy stages k z

end Step17Source.Occupied.Marked
