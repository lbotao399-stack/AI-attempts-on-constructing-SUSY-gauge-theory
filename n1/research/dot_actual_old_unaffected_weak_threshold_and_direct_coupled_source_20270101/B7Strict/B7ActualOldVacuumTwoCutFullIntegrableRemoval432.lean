import B7ActualOldVacuumTwoCutMagneticUndividedRemoval432

/-! No rest-integrability callback: derive it from original full link
integrability, under the same pointwise whole-observer gauge identity.
This applies to both original no-seam and magnetic Haar coordinates. -/
noncomputable section
namespace B7ActualOldVacuumTwoCut
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]
local instance : Fintype (Cut P hP):=Fintype.ofFinite _
local instance : Fintype (Rest P hP):=Fintype.ofFinite _
local instance : IsProbabilityMeasure (cutMeasure P hP):=by unfold cutMeasure;infer_instance
local instance : IsProbabilityMeasure (restMeasure P hP):=by unfold restMeasure;infer_instance

theorem actual_rest_integrable_of_full
    (e:Config (2*P)≃ᵐ (Cut P hP→SU2)×(Rest P hP→SU2))
    (he:MeasurePreserving e (linkMeasure (2*P)) ((cutMeasure P hP).prod (restMeasure P hP)))
    (F:Config (2*P)→ℂ)
    (hF:∀U,F U=F (cutFixedConfig P hP (e U).2))
    (hInt:Integrable F (linkMeasure (2*P))) :
    Integrable (fun R:Rest P hP→SU2=>F (cutFixedConfig P hP R)) (restMeasure P hP):=by
  have hi:Integrable (F ∘ e.symm) ((cutMeasure P hP).prod (restMeasure P hP)):=
    (MeasurePreserving.symm e he).integrable_comp_of_integrable hInt
  obtain ⟨c,hc⟩:=hi.prod_right_ae.exists
  convert hc using 1
  funext R
  change F (cutFixedConfig P hP R)=F (e.symm (c,R))
  rw [hF (e.symm (c,R)),MeasurableEquiv.apply_symm_apply]

theorem actual_undivided_cut_remove_of_full (F:Config (2*P)→ℂ)
    (hGauge:∀U,F U=F (moved P hP U))
    (hInt:Integrable F (linkMeasure (2*P))):
    (∫ U,F U ∂linkMeasure (2*P))=
      ∫ R,F (cutFixedConfig P hP R) ∂restMeasure P hP:=by
  apply actual_undivided_cut_remove P hP F hGauge
  apply actual_rest_integrable_of_full P hP (cutCoordinates P hP) (actual_cut_coordinates_measure P hP) F _ hInt
  intro U
  rw [hGauge U,actual_moved_eq_cutFixedConfig]

theorem actual_magnetic_undivided_cut_remove_of_full (Ω:Fin 4→SU2)
    (F:Config (2*P)→ℂ)
    (hGauge:∀U,F U=F (movedSeam P hP Ω U))
    (hInt:Integrable F (linkMeasure (2*P))):
    (∫ U,F U ∂linkMeasure (2*P))=
      ∫ R,F (cutFixedConfig P hP R) ∂restMeasure P hP:=by
  apply actual_magnetic_undivided_cut_remove P hP Ω F hGauge
  apply actual_rest_integrable_of_full P hP (seamCutCoordinates P hP Ω)
    (actual_seam_cut_coordinates_measure P hP Ω) F _ hInt
  intro U
  rw [hGauge U,actual_movedSeam_eq_cutFixedConfig]

#print axioms actual_rest_integrable_of_full
#print axioms actual_undivided_cut_remove_of_full
#print axioms actual_magnetic_undivided_cut_remove_of_full
end B7ActualOldVacuumTwoCut
