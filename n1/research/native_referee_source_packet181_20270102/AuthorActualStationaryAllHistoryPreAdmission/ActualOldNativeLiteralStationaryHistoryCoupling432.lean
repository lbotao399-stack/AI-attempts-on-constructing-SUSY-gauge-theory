import ActualOldNativeLiteralStationaryWidths432
import ActualOldNativeScheduledLiteralHistoryPrefix432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000

def actualOldNativeStationaryIncrement432(L:ℕ):ℝ:=11*Real.log (L:ℝ)/(3*Real.pi^2)

/-- Literal earlier inverse coupling is the terminal inverse coupling
plus the original stationary increments of the remaining ordinary
steps. No independently fitted coupling sequence. -/
def actualOldNativeStationaryHistoryCoupling432(xTerminal:ℝ)(tail:List ActualOrdinaryHistoryStep):ℝ:=
  xTerminal+(tail.map (fun s=>actualOldNativeStationaryIncrement432 s.L)).sum

theorem actualOldNativeStationaryHistoryCouplingCons432(x:ℝ)(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep):
    actualOldNativeStationaryHistoryCoupling432 x (s::tail)=
    actualOldNativeStationaryHistoryCoupling432 x tail+actualOldNativeStationaryIncrement432 s.L:=by
  simp only [actualOldNativeStationaryHistoryCoupling432,List.map_cons,List.sum_cons]
  ring

theorem actualOldNativeStationaryHistoryCouplingLower432(x:ℝ)(tail:List ActualOrdinaryHistoryStep):
    x≤actualOldNativeStationaryHistoryCoupling432 x tail:=by
  induction tail with
  | nil=>simp [actualOldNativeStationaryHistoryCoupling432]
  | cons s tail ih=>
    rw [actualOldNativeStationaryHistoryCouplingCons432]
    have hL:1≤(s.L:ℝ):=by exact_mod_cast s.hL
    have hh:0≤actualOldNativeStationaryIncrement432 s.L:=by
      have h:=Real.log_nonneg hL;unfold actualOldNativeStationaryIncrement432;positivity
    linarith

/-- This is the original physical row record at the literal stage
suffix. Its input and output widths are τ of the exact adjacent
couplings; the next actual row uses precisely the same output width. -/
def actualOldNativeStationaryHistoryRows432
    (xTerminal bf bc Rsel:ℝ)(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep):ActualPhysicalRowScalars:=
  actualOldNativeLiteralStationaryRows432 s.L bf bc Rsel (actualOldNativeStationaryHistoryCoupling432 xTerminal tail)

theorem actualOldNativeStationaryHistoryRowsExact432
    (xTerminal bf bc Rsel:ℝ)(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep):
    let v:=actualOldNativeStationaryHistoryRows432 xTerminal bf bc Rsel s tail
    v.t=actualOldNativeLiteralStationaryWidth432 (actualOldNativeStationaryHistoryCoupling432 xTerminal (s::tail))∧
    v.tc=actualOldNativeLiteralStationaryWidth432 (actualOldNativeStationaryHistoryCoupling432 xTerminal tail):=by
  intro v
  refine ⟨?_,rfl⟩
  rw [actualOldNativeStationaryHistoryCouplingCons432]
  rfl

theorem actualOldNativeStationaryHistoryRowsAdjacent432
    (xTerminal bf bc bnext cnext Rsel Rnext:ℝ)(s t:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep):
    (actualOldNativeStationaryHistoryRows432 xTerminal bf bc Rsel s (t::tail)).tc=
      (actualOldNativeStationaryHistoryRows432 xTerminal bnext cnext Rnext t tail).t:=
  (actualOldNativeStationaryHistoryRowsExact432 xTerminal bf bc Rsel s (t::tail)).2.trans
    (actualOldNativeStationaryHistoryRowsExact432 xTerminal bnext cnext Rnext t tail).1.symm
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryHistoryCouplingLower432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryHistoryRowsExact432
#print axioms Step17Source.Occupied.Marked.actualOldNativeStationaryHistoryRowsAdjacent432
