import B7ActualOldOriginalAPLowSubspaceTransfer432

/-! Actual same-law restricted common-support comparison. Integrate a
literal original A/P local Majorana entry difference against the SAME
one of the actual original bare gauge weights, using original continuous
extensions on common support. No A/P full-measure equivalence inferred. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1SourceWellDefinedU01
open LatticeGap MeasureTheory
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def commonAdmission (β:ℝ):Set (Config n):=
  {U|gaugeDensity β U≠0 ∧ Magnetic.gaugeDensity β U≠0}

theorem commonAdmission_meas (β:ℝ):MeasurableSet (commonAdmission (n:=n) β):=by
  exact ((isClosed_eq (gaugeDensity_continuous (n:=n) β) continuous_const).measurableSet.compl).inter
    ((isClosed_eq (LatticeDag.Periodic.gaugeDensity_continuous (n:=n) β) continuous_const).measurableSet.compl)

theorem actual_cutoffBump_nonneg (u:Mat2):0≤cutoffBump u:=by
  unfold cutoffBump
  split <;> positivity

theorem actual_plaquetteWeight_nonneg (β:ℝ)(u:Mat2):0≤plaquetteWeight β u:=by
  unfold plaquetteWeight collar
  apply mul_nonneg (Real.exp_nonneg _)
  apply integral_nonneg
  intro v
  exact mul_nonneg (actual_cutoffBump_nonneg _) (actual_cutoffBump_nonneg _)

theorem actual_A_gaugeDensity_nonneg (β:ℝ)(U:Config n):0≤gaugeDensity β U:=by
  unfold gaugeDensity
  apply Finset.prod_nonneg;intro x hx
  apply Finset.prod_nonneg;intro μ hμ
  apply Finset.prod_nonneg;intro ν hν
  split
  · exact actual_plaquetteWeight_nonneg _ _
  · norm_num

theorem actual_P_gaugeDensity_nonneg (β:ℝ)(U:Config n):0≤Magnetic.gaugeDensity β U:=by
  unfold Magnetic.gaugeDensity
  apply Finset.prod_nonneg;intro x hx
  apply Finset.prod_nonneg;intro μ hμ
  apply Finset.prod_nonneg;intro ν hν
  split
  · exact actual_plaquetteWeight_nonneg _ _
  · norm_num

theorem sameLaw_commonSupport_integral (β m:ℝ)(R:ℕ)(i j:Slot n)
    (h:InteriorMargin (2*R) i.1)(w:Config n→ℝ)(hw:Continuous w)(hw0:∀U,0≤w U):
    ‖∫ U in commonAdmission β,(w U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure n‖≤
      (512 * |1-m| * qBound^R)*(∫ U in commonAdmission β,w U ∂linkMeasure n):=by
  let S:=commonAdmission (n:=n) β
  let F:Config n→ℂ:=fun U=>(w U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j)
  let G:Config n→ℂ:=fun U=>(w U:ℂ)*(majoranaExtension U m i j-LatticeDag.Periodic.extension U m i j)
  let C:ℝ:=512 * |1-m| * qBound^R
  letI : IsFiniteMeasure (linkMeasure n):=by unfold linkMeasure;infer_instance
  have hS:MeasurableSet S:=commonAdmission_meas β
  have hG:Continuous G:=(Complex.continuous_ofReal.comp hw).mul
    (((continuous_apply j).comp ((continuous_apply i).comp (majoranaExtension_continuous m))).sub
      ((continuous_apply j).comp ((continuous_apply i).comp (LatticeDag.Periodic.extension_continuous m))))
  have hGi:Integrable G (linkMeasure n):=hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq:F=ᵐ[(linkMeasure n).restrict S] G:=by
    filter_upwards [ae_restrict_mem hS] with U hU
    change U∈commonAdmission β at hU
    change gaugeDensity β U≠0 ∧ Magnetic.gaugeDensity β U≠0 at hU
    change (w U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j)=
      (w U:ℂ)*(majoranaExtension U m i j-LatticeDag.Periodic.extension U m i j)
    rw [majoranaExtension_eq_actual β m U (actual_slack_admitted β U hU.1),
      LatticeDag.Periodic.extension_eq hU.2 m]
  have hFi:Integrable F ((linkMeasure n).restrict S):=hGi.restrict.congr heq.symm
  have hwi:Integrable w ((linkMeasure n).restrict S):=
    (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
  have hbound:∀ᵐU ∂(linkMeasure n).restrict S,‖F U‖≤C*w U:=by
    filter_upwards [ae_restrict_mem hS] with U hU
    change gaugeDensity β U≠0 ∧ Magnetic.gaugeDensity β U≠0 at hU
    have ht:=actual_AP_uniform_local_majorana_margin U β m R i j hU.1 hU.2 h
    change ‖(w U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j)‖≤C*w U
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw0 U),mul_comm C]
    exact mul_le_mul_of_nonneg_left ht (hw0 U)
  change ‖∫ U,F U ∂((linkMeasure n).restrict S)‖≤C*(∫ U,w U ∂((linkMeasure n).restrict S))
  calc
    _≤∫ U,‖F U‖ ∂((linkMeasure n).restrict S):=norm_integral_le_integral_norm _
    _≤∫ U,C*w U ∂((linkMeasure n).restrict S):=integral_mono_ae hFi.norm (hwi.const_mul C) hbound
    _=_:=integral_const_mul _ _

theorem actual_A_sameLaw_commonSupport_integral (β m:ℝ)(R:ℕ)(i j:Slot n)
    (h:InteriorMargin (2*R) i.1):
    ‖∫ U in commonAdmission β,(gaugeDensity β U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure n‖≤
      (512 * |1-m| * qBound^R)*(∫ U in commonAdmission β,gaugeDensity β U ∂linkMeasure n):=
  sameLaw_commonSupport_integral β m R i j h (gaugeDensity β) (gaugeDensity_continuous β)
    (actual_A_gaugeDensity_nonneg β)

theorem actual_P_sameLaw_commonSupport_integral (β m:ℝ)(R:ℕ)(i j:Slot n)
    (h:InteriorMargin (2*R) i.1):
    ‖∫ U in commonAdmission β,(Magnetic.gaugeDensity β U:ℂ)*(majoranaMatrix U m i j-Magnetic.majorana U m i j) ∂linkMeasure n‖≤
      (512 * |1-m| * qBound^R)*(∫ U in commonAdmission β,Magnetic.gaugeDensity β U ∂linkMeasure n):=
  sameLaw_commonSupport_integral β m R i j h (Magnetic.gaugeDensity β)
    (LatticeDag.Periodic.gaugeDensity_continuous β) (actual_P_gaugeDensity_nonneg β)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_sameLaw_commonSupport_integral
#print axioms B7ActualOldOriginalObsGauge.actual_P_sameLaw_commonSupport_integral
