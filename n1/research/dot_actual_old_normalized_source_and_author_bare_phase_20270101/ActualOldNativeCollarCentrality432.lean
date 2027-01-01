import ActualNativeCollarCompensatedStartup

/-! Exact native OLD Wilson collar invariance under group
conjugation/inversion on literal normalized SU2 Haar.
No external measure changes; zeros included. Source-only. -/
namespace XuGap.ActualNativeCollarCompensatedStartup
open MeasureTheory Matrix
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix
noncomputable section

theorem actualOldTraceGroupConjugate432(w u:SU2):
    traceReal (fundamental (w*u*w⁻¹))=traceReal (fundamental u):=by
  unfold traceReal
  rw [fund_mul,fund_mul,fund_inv,
    Matrix.trace_mul_comm (fundamental w*fundamental u) (star (fundamental w)),
    ←Matrix.mul_assoc,fund_unitaryL,Matrix.one_mul]

theorem actualOldTraceGroupInverse432(u:SU2):
    traceReal (fundamental u⁻¹)=traceReal (fundamental u):=by
  rw [fund_inv]
  simp [traceReal,Matrix.trace,Matrix.star_apply]

theorem actualOldBumpGroupConjugate432(w u:SU2):
    originalBumpOnSU2 (w*u*w⁻¹)=originalBumpOnSU2 u:=by
  unfold originalBumpOnSU2 cutoffBump
  rw [actualOldTraceGroupConjugate432]

theorem actualOldCollarGroupInverse432(u:SU2):
    collar (fundamental u⁻¹)=collar (fundamental u):=by
  rw [actualCollarOnGroup,actualCollarOnGroup]
  let f:=originalBumpOnSU2
  have h:∫v:SU2,f v*f (u*v) ∂gaugeHaar=
      ∫v:SU2,f v*f (u⁻¹*v) ∂gaugeHaar:=by
    calc
      _=∫v:SU2,f (u⁻¹*v)*f (u*(u⁻¹*v)) ∂gaugeHaar:=by
        symm
        exact integral_mul_left_eq_self (fun v:SU2=>f v*f (u*v)) u⁻¹
      _=_:=by
        apply integral_congr_ae
        filter_upwards [] with v
        rw [←mul_assoc,mul_inv_cancel,one_mul,mul_comm]
  simpa [f] using h

theorem actualOldCollarGroupConjugate432(w u:SU2):
    collar (fundamental (w*u*w⁻¹))=collar (fundamental u):=by
  rw [actualCollarOnGroup,actualCollarOnGroup]
  let f:=originalBumpOnSU2
  let F:=fun v:SU2=>f v*f ((w*u*w⁻¹)⁻¹*v)
  have hH:∫v:SU2,F (w*v*w⁻¹) ∂gaugeHaar=∫v:SU2,F v ∂gaugeHaar:=by
    calc
      _=∫v:SU2,F (v*w⁻¹) ∂gaugeHaar:=
        integral_mul_left_eq_self (fun v:SU2=>F (v*w⁻¹)) w
      _=_:=integral_mul_right_eq_self F w⁻¹
  change (∫v:SU2,F v ∂gaugeHaar)=_
  rw [←hH]
  apply integral_congr_ae
  filter_upwards [] with v
  have harg:(w*u*w⁻¹)⁻¹*(w*v*w⁻¹)=w*(u⁻¹*v)*w⁻¹:=by group
  change f (w*v*w⁻¹)*f ((w*u*w⁻¹)⁻¹*(w*v*w⁻¹))=_
  simp [harg,f,actualOldBumpGroupConjugate432]

theorem actualOldPlaquetteWeightGroupInverse432(β:ℝ)(u:SU2):
    plaquetteWeight β (fundamental u⁻¹)=plaquetteWeight β (fundamental u):=by
  simp [plaquetteWeight,actualOldTraceGroupInverse432,actualOldCollarGroupInverse432]

theorem actualOldPlaquetteWeightGroupConjugate432(β:ℝ)(w u:SU2):
    plaquetteWeight β (fundamental (w*u*w⁻¹))=plaquetteWeight β (fundamental u):=by
  simp [plaquetteWeight,actualOldTraceGroupConjugate432,actualOldCollarGroupConjugate432]

end
end XuGap.ActualNativeCollarCompensatedStartup
