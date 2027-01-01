import B7ActualOldVacuumTwoCutHaar432
import Mathlib.MeasureTheory.Integral.Prod

/-! Remove old physical crossing variables only after the whole original
auxiliary observer is gauge invariant under cutGauge. Remaining raw
holonomy retained. Exact undivided integral, not pointwise overlap ratio. -/
noncomputable section
namespace B7ActualOldVacuumTwoCut
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

def cutFixedConfig (R:Rest P hP→SU2):Config (2*P):=by
  classical
  exact fun e=>if h:isCut P hP e then 1 else R ⟨e,h⟩

theorem actual_moved_eq_cutFixedConfig (U:Config (2*P)):
    moved P hP U=cutFixedConfig P hP (cutCoordinates P hP U).2:=by
  classical
  funext e
  by_cases h:isCut P hP e
  · simp only [cutFixedConfig,dif_pos h]
    obtain ⟨x,hx|hx⟩:=h
    · rw [hx,entry_fixed]
    · rw [hx,exit_fixed]
  · simp only [cutFixedConfig,dif_neg h]
    exact (cutCoordinates_second P hP U ⟨e,h⟩).symm

theorem actual_undivided_cut_remove (F:Config (2*P)→ℂ)
    (hGauge:∀U,F U=F (moved P hP U))
    (hInt:Integrable (fun R:Rest P hP→SU2=>F (cutFixedConfig P hP R)) (restMeasure P hP)):
    (∫ U,F U ∂linkMeasure (2*P))=
      ∫ R,F (cutFixedConfig P hP R) ∂restMeasure P hP:=by
  have h:=actual_cut_coordinates_measure P hP
  have hp:MeasurePreserving (fun U:Config (2*P)=>(cutCoordinates P hP U).2)
      (linkMeasure (2*P)) (restMeasure P hP):=
    (measurePreserving_snd (μ:=cutMeasure P hP) (ν:=restMeasure P hP)).comp h
  have ha:AEStronglyMeasurable (fun R:Rest P hP→SU2=>F (cutFixedConfig P hP R))
      (Measure.map (fun U:Config (2*P)=>(cutCoordinates P hP U).2) (linkMeasure (2*P))):=by
    rw [hp.map_eq]; exact hInt.aestronglyMeasurable
  rw [←hp.map_eq,integral_map hp.aemeasurable ha]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [hGauge U,actual_moved_eq_cutFixedConfig]

end B7ActualOldVacuumTwoCut
