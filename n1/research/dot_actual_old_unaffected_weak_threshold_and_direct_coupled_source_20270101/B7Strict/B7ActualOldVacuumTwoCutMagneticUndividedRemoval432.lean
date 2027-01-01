import B7ActualOldVacuumTwoCutUndividedRemoval432
import B7ActualOldVacuumTwoCutMagneticHaar432

/-! Original magnetic current-axis cut removal, with true same full
auxiliary observer gauge invariant under deck-conjugated move. -/
noncomputable section
namespace B7ActualOldVacuumTwoCut
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)](Ω:Fin 4→SU2)

theorem actual_movedSeam_eq_cutFixedConfig (U:Config (2*P)):
    movedSeam P hP Ω U=cutFixedConfig P hP (seamCutCoordinates P hP Ω U).2:=by
  classical
  funext e
  by_cases h:isCut P hP e
  · simp only [cutFixedConfig,dif_pos h]
    obtain ⟨x,hx|hx⟩:=h
    · rw [hx,entrySeam_fixed]
    · rw [hx,exitSeam_fixed]
  · simp only [cutFixedConfig,dif_neg h]
    exact (seamCutCoordinates_second P hP Ω U ⟨e,h⟩).symm

theorem actual_magnetic_undivided_cut_remove (F:Config (2*P)→ℂ)
    (hGauge:∀U,F U=F (movedSeam P hP Ω U))
    (hInt:Integrable (fun R:Rest P hP→SU2=>F (cutFixedConfig P hP R)) (restMeasure P hP)):
    (∫ U,F U ∂linkMeasure (2*P))=
      ∫ R,F (cutFixedConfig P hP R) ∂restMeasure P hP:=by
  have h:=actual_seam_cut_coordinates_measure P hP Ω
  have hp:MeasurePreserving (fun U:Config (2*P)=>(seamCutCoordinates P hP Ω U).2)
      (linkMeasure (2*P)) (restMeasure P hP):=
    (measurePreserving_snd (μ:=cutMeasure P hP) (ν:=restMeasure P hP)).comp h
  have ha:AEStronglyMeasurable (fun R:Rest P hP→SU2=>F (cutFixedConfig P hP R))
      (Measure.map (fun U:Config (2*P)=>(seamCutCoordinates P hP Ω U).2) (linkMeasure (2*P))):=by
    rw [hp.map_eq]; exact hInt.aestronglyMeasurable
  rw [←hp.map_eq,integral_map hp.aemeasurable ha]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [hGauge U,actual_movedSeam_eq_cutFixedConfig]

end B7ActualOldVacuumTwoCut
