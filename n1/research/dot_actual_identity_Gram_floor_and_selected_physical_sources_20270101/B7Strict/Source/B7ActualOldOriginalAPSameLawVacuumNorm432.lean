import B7ActualOldOriginalAPSameLawLocalIntegral432

/-! Same chosen original physical absolute vacuum weight on common admission.
This is an actual positive total-variation law, not a comparison of full
distinct A/P normalized signed ensembles. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1SourceWellDefinedU01 LatticeGap MeasureTheory
variable {n:ℕ}[NeZero n]

def AvacAbs (β m:ℝ)(U:Config n):ℝ:=‖(gaugeDensity β U:ℂ)*vacuum U m‖
def PvacAbs (β m:ℝ)(U:Config n):ℝ:=‖(Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U m 1‖

theorem AvacAbs_continuous (β m:ℝ):Continuous (AvacAbs (n:=n) β m):=by
  unfold AvacAbs
  have h:=actual_weighted_word_continuous β m 0
    (fun (_:Config n) (j:Fin 0)=>Fin.elim0 j) continuous_const
    (fun U hU=>actual_slack_admitted β U hU)
  simpa only [fieldWord_empty] using h.norm

theorem PvacAbs_continuous (β m:ℝ):Continuous (PvacAbs (n:=n) β m):=
  (LatticeDag.Periodic.berezin_continuous β m 1).norm

theorem actual_A_absVacuum_sameLaw_commonSupport_integral (β m:ℝ)(R:ℕ)(i j:Slot n)
    (h:InteriorMargin (2*R) i.1):
    ‖∫ U in commonAdmission β,(AvacAbs β m U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure n‖≤
      (512 * |1-m| * qBound^R)*(∫ U in commonAdmission β,AvacAbs β m U ∂linkMeasure n):=
  sameLaw_commonSupport_integral β m R i j h (AvacAbs β m) (AvacAbs_continuous β m)
    (fun _=>norm_nonneg _)

theorem actual_P_absVacuum_sameLaw_commonSupport_integral (β m:ℝ)(R:ℕ)(i j:Slot n)
    (h:InteriorMargin (2*R) i.1):
    ‖∫ U in commonAdmission β,(PvacAbs β m U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure n‖≤
      (512 * |1-m| * qBound^R)*(∫ U in commonAdmission β,PvacAbs β m U ∂linkMeasure n):=
  sameLaw_commonSupport_integral β m R i j h (PvacAbs β m) (PvacAbs_continuous β m)
    (fun _=>norm_nonneg _)

theorem actual_A_absVacuum_sameLaw_normalized (β m:ℝ)(R:ℕ)(i j:Slot n)
    (h:InteriorMargin (2*R) i.1)
    (hZ:0<∫ U in commonAdmission β,AvacAbs β m U ∂linkMeasure n):
    ‖(∫ U in commonAdmission β,(AvacAbs β m U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure n)/
      Complex.ofReal (∫ U in commonAdmission β,AvacAbs β m U ∂linkMeasure n)‖≤512 * |1-m| * qBound^R:=by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hZ,div_le_iff₀ hZ]
  exact actual_A_absVacuum_sameLaw_commonSupport_integral β m R i j h

theorem actual_P_absVacuum_sameLaw_normalized (β m:ℝ)(R:ℕ)(i j:Slot n)
    (h:InteriorMargin (2*R) i.1)
    (hZ:0<∫ U in commonAdmission β,PvacAbs β m U ∂linkMeasure n):
    ‖(∫ U in commonAdmission β,(PvacAbs β m U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure n)/
      Complex.ofReal (∫ U in commonAdmission β,PvacAbs β m U ∂linkMeasure n)‖≤512 * |1-m| * qBound^R:=by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hZ,div_le_iff₀ hZ]
  exact actual_P_absVacuum_sameLaw_commonSupport_integral β m R i j h

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_absVacuum_sameLaw_normalized
#print axioms B7ActualOldOriginalObsGauge.actual_P_absVacuum_sameLaw_normalized
