import B7ActualOldOneForestSelectedPhysicalChart432
import B7ActualOldChronologicalOneUsedStage432
import ActualExplicitStationaryMeasuredChronologyJan02

/-! Gauge-only projection of the exact original one-forest selected
chart for the explicit stationary candidate. No old canonical graph
state or historical fitted row is supplied. T is the actual newly
constructed physical stationary template, with its measured row,
same actual forest and genuine shared reference table. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPredictorTrueMean851 XuGap.ActualRepairReferenceCell851
open scoped BigOperators
variable {N M:ℕ+}{Read Key I J Seed:Type}
  [Fintype I][Nonempty I][DecidableEq I]
  [Fintype J][Nonempty J][DecidableEq J][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (P:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)
local notation "C"=>P.common
local notation "Tree"=>actualOldOrdinaryForestTreeMask432 C.forest
variable (V:Config M.val)
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I)
    C.gaugeStep C.hNM C.cutF V)
variable (v:ActualPhysicalRowScalars)
variable (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
  (fun _=>(1:ℝ)/(C.gaugeStep.L:ℝ)^(4*C.gaugeStep.J))≠0)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Act"=>ActualOldOrdinaryActiveCol432 N M C.gaugeStep.L sites r Tree
local notation "w0"=>actualOldOrdinaryNativeWindows432 N M C.gaugeStep.L sites r Tree
variable (Sraw:Finset (Link N.val))(Zreads:Finset Act)

def actualExplicitGaugeUsedJan02:Finset Act:=
  actualOldComponentCoordinates432 w0 Sraw Zreads

local notation "Used"=>actualExplicitGaugeUsedJan02 P sites r Sraw Zreads
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
variable (unused:Act→ℝ)(y:ℝ)(hy:0<y)

/-- Exact old geometric selected rows on the candidate's own measured
gauge row and history. None of the historical canonical graph labels
or old fitted S is consulted by this actual constructor. -/
def actualExplicitGaugeChartJan02:
    ActualOrdinaryHeldPhysicalCoordinates N Act (ActualOldAllChannelInputRow432 N M):=
  let rows:=actualOldOrdinarySelectedRowsOnPhysicalChart432 T C.gaugeHs C.row v C.cutC hnz
      cut sites r Tree UF dchart cfrozen χfrozen
  actualOldOrdinaryNativeHeldChart432 N M C.gaugeStep.L V sites r Tree
    rows Used UF unused y hy C.cutF

local notation "A"=>actualExplicitGaugeChartJan02 P V T v hnz cut sites r Sraw Zreads
    UF dchart cfrozen χfrozen unused y hy

theorem actualExplicitGaugeChartUsedJan02:
    A.used=actualOldComponentCoordinates432 A.w Sraw Zreads:=rfl

theorem actualExplicitGaugeChartRowsJan02:
    A.rows=actualOldOrdinarySelectedRowsOnPhysicalChart432 T C.gaugeHs C.row v C.cutC hnz
      cut sites r Tree UF dchart cfrozen χfrozen:=rfl

/-- Same actual moving physical raw gauge owner source and copied
reference; no forward conditional likelihood substituted. -/
variable (Qraw:Used→Config M.val)
def actualExplicitGaugeMovingJan02 (z:Used→ℝ)(h:ActualFirstSignedChannel432):=
  actualOldReverseHeldMovingInput432 A C.gaugeHs C.gaugeStep C.row v V C.cutC Qraw cut z h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualExplicitGaugeChartUsedJan02
#print axioms Step17Source.Occupied.Marked.actualExplicitGaugeChartRowsJan02
