import ActualOldNativeRawLocalTreeGaugeMeasure432
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact bare-Haar removal of the original local forest: the literal
physical free-coordinate marginal is product Haar; a gauge-invariant
integrand factors via the actual tree-fixed slice. No interacting
measure or partition normalization is presumed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 MeasureTheory
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)(tag:Site M.val→FrameOrder)
local instance : Fintype (RawLocalTreeEdge432 step hn tag):=Fintype.ofFinite _
local instance : Fintype (RawLocalFreeEdge432 step hn tag):=Fintype.ofFinite _
local instance : IsProbabilityMeasure (actualOldRawLocalTreeMeasure432 step hn tag):=by
  unfold actualOldRawLocalTreeMeasure432;infer_instance
local instance : IsProbabilityMeasure (actualOldRawLocalFreeMeasure432 step hn tag):=by
  unfold actualOldRawLocalFreeMeasure432;infer_instance

theorem actualOldRawLocalGaugeFreeMeasure432:
    MeasurePreserving (fun U:Config N.val=>(actualOldRawLocalGaugeCoordinates432 step hn tag U).2)
      (linkMeasure N.val) (actualOldRawLocalFreeMeasure432 step hn tag):=
  (measurePreserving_snd (μ:=actualOldRawLocalTreeMeasure432 step hn tag)
    (ν:=actualOldRawLocalFreeMeasure432 step hn tag)).comp (actualOldRawLocalGaugeCoordinatesMeasure432 step hn tag)

theorem actualOldRawLocalGaugeFreeIntegral432(F:Config N.val→ℂ)
    (hf:AEStronglyMeasurable (fun v:RawLocalFreeEdge432 step hn tag→SU2=>
      F (actualOldRawLocalFillFree432 step hn tag v)) (actualOldRawLocalFreeMeasure432 step hn tag))
    (hInv:∀U:Config N.val,F U=F (fun e=>actualOldNativeRawLocalTreeGauge432 step hn tag U e.1*U e*
      (actualOldNativeRawLocalTreeGauge432 step hn tag U (advance e.1 e.2))⁻¹)):
    (∫ U,F U ∂linkMeasure N.val)=
      ∫ v,F (actualOldRawLocalFillFree432 step hn tag v) ∂actualOldRawLocalFreeMeasure432 step hn tag:=by
  have hm:=actualOldRawLocalGaugeFreeMeasure432 step hn tag
  have hmap:=integral_map hm.measurable.aemeasurable
    (f:=fun v=>F (actualOldRawLocalFillFree432 step hn tag v))
    (hm.map_eq.symm ▸ hf)
  rw [hm.map_eq] at hmap
  rw [hmap]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [actualOldRawLocalGaugeCoordinatesReduced432 step hn tag]
  exact hInv U

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalGaugeFreeMeasure432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalGaugeFreeIntegral432
