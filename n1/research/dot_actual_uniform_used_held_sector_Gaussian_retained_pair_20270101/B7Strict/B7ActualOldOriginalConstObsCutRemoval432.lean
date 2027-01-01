import B7ActualOldOriginalPlusSite432
import B7ActualOldOriginalABareCutRemoveAllMass432
import B7ActualOldOriginalPBareCutRemoveActual432

/-! Exact original finite undivided A/P observable reduction for genuine
gauge invariant constant physical Obs elements. This includes actual plus
operators with their physical coefficients and contact subtraction. Not a
comparison between the two environments. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap LatticeDag.Exchange XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open B7ActualOldVacuumTwoCut B7ActualOldOriginalA B7ActualOldOriginalP
open scoped Matrix BigOperators
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

theorem actual_A_constObserver_cut_remove (β m:ℝ)(O:Obs (2*P))
    (hO:∀g:Site (2*P)→SU2,obsGauge g O=O):
    (∫ U,(gaugeDensity β U:ℂ)*LatticeGap.berezin U m O ∂linkMeasure (2*P))=
      ∫ R,(gaugeDensity β (cutFixedConfig P hP R):ℂ)*
        LatticeGap.berezin (cutFixedConfig P hP R) m O ∂restMeasure P hP:=by
  apply actual_undivided_cut_remove_of_full P hP
  · intro U
    rw [actual_A_gaugeDensity_move P hP β U,berezin_eq,berezin_eq,
      actual_A_majorana_cutMove P hP U m,actual_whole_berezin_gauge,hO]
  · letI : IsFiniteMeasure (linkMeasure (2*P)):=by unfold linkMeasure;infer_instance
    exact (LatticeDag.Compact.berezin_continuous β m O).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem actual_P_constObserver_cut_remove (β m:ℝ)(O:Obs (2*P))
    (hO:∀g:Site (2*P)→SU2,obsGauge g O=O):
    Magnetic.integral β m (fun _=>O)=
      ∫ R,(Magnetic.gaugeDensity β (cutFixedConfig P hP R):ℂ)*
        Magnetic.berezin (cutFixedConfig P hP R) m O ∂restMeasure P hP:=by
  unfold Magnetic.integral
  apply actual_magnetic_undivided_cut_remove_of_full P hP Magnetic.omega
  · intro U
    rw [originalMagneticGaugeDensity_moved P hP β U,magnetic_eq,magnetic_eq,
      originalP_majorana_cutMove P hP U m,actual_whole_berezin_gauge,hO]
  · letI : IsFiniteMeasure (linkMeasure (2*P)):=by unfold linkMeasure;infer_instance
    exact (LatticeDag.Periodic.berezin_continuous β m O).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_constObserver_cut_remove
#print axioms B7ActualOldOriginalObsGauge.actual_P_constObserver_cut_remove
