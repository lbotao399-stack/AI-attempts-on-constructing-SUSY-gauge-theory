import B7ActualOldVacuumGaugeCollarGram432

/-! Actual original fundamental plaquette weight is conjugacy invariant.
Uses same compact Haar collar, not a Wilson-only substitute. -/
noncomputable section
namespace B7ActualOldVacuumGaugeGram
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open B7ActualOldNativeDoubledNode
open scoped Matrix
local instance : Measure.IsMulRightInvariant gaugeHaar:=old_haar_right

theorem actual_trace_conj (g u:SU2):
    traceReal (fundamental (g*u*g⁻¹))=traceReal (fundamental u):=by
  rw [mat_mul,mat_mul]
  unfold traceReal
  rw [Matrix.trace_mul_comm,←mul_assoc,←mat_mul,inv_mul_cancel]
  change (Matrix.trace ((1:Mat2)*fundamental u)).re=_
  rw [one_mul]

theorem actual_bump_conj (g u:SU2):
    cutoffBump (fundamental (g*u*g⁻¹))=cutoffBump (fundamental u):=by
  simp only [cutoffBump,actual_trace_conj]

theorem actual_bumpTranslate_conj (g u v:SU2):
    bumpTranslate (g*u*g⁻¹) (g*v*g⁻¹)=bumpTranslate u v:=by
  unfold bumpTranslate
  rw [show (g*u*g⁻¹)⁻¹*(g*v*g⁻¹)=g*(u⁻¹*v)*g⁻¹ by simp [mul_assoc],
    actual_bump_conj]

theorem actual_collar_conj (g u:SU2):
    collar (fundamental (g*u*g⁻¹))=collar (fundamental u):=by
  have h:MeasurePreserving (fun v:SU2=>g*v*g⁻¹) gaugeHaar gaugeHaar:=
    (measurePreserving_mul_right gaugeHaar g⁻¹).comp (measurePreserving_mul_left gaugeHaar g)
  have hm:AEStronglyMeasurable (fun v:SU2=>bumpTranslate 1 v*bumpTranslate (g*u*g⁻¹) v)
      (Measure.map (fun v:SU2=>g*v*g⁻¹) gaugeHaar):=by
    rw [h.map_eq]
    exact ((original_bumpTranslate_measurable 1).mul
      (original_bumpTranslate_measurable (g*u*g⁻¹))).aestronglyMeasurable
  have h1:=actual_collar_half_unconditional (1:SU2) (g*u*g⁻¹)
  have h2:=actual_collar_half_unconditional (1:SU2) u
  simp only [inv_one,one_mul] at h1 h2
  rw [h1,h2]
  calc
    _ = ∫v:SU2,bumpTranslate 1 (g*v*g⁻¹)*bumpTranslate (g*u*g⁻¹) (g*v*g⁻¹) ∂gaugeHaar := by
      rw [←integral_map h.aemeasurable hm,h.map_eq]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with v
      have hh:=actual_bumpTranslate_conj g (1:SU2) v
      simp only [mul_one,mul_inv_cancel] at hh
      rw [hh,actual_bumpTranslate_conj]

theorem actual_plaquetteWeight_conj (β:ℝ)(g u:SU2):
    plaquetteWeight β (fundamental (g*u*g⁻¹))=plaquetteWeight β (fundamental u):=by
  simp only [plaquetteWeight,actual_trace_conj,actual_collar_conj]

end B7ActualOldVacuumGaugeGram
#print axioms B7ActualOldVacuumGaugeGram.actual_plaquetteWeight_conj
