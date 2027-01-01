import B7ActualOldOriginalAPSameLawVacuumNorm432

/-! Common original A/P admission is nonempty open and carries positive
actual bare gauge mass for either bare weight. Absolute vacuum restricted
mass positivity reduces to the corresponding exact original flat nonzero
vacuum reference, not any artificial measure assumption. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap MeasureTheory
variable {n:ℕ}[NeZero n]

def identityRaw (n:ℕ):Config n:=fun _=>1

theorem actual_collar_identity_positive:0<collar (1:Mat2):=by
  unfold collar
  simp only [star_one,one_mul]
  let f:SU2→ℝ:=fun v=>cutoffBump (fundamental v)*cutoffBump (fundamental v)
  have hfc:Continuous f:=(cutoffBump_continuous.comp fundamental_continuous).mul
    (cutoffBump_continuous.comp fundamental_continuous)
  have hfint:Integrable f gaugeHaar:=hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hfpos:0≤f:=fun _=>mul_nonneg (actual_cutoffBump_nonneg _) (actual_cutoffBump_nonneg _)
  have hfone:f (1:SU2)≠0:=by
    unfold f cutoffBump fundamental XuGap.ActualSU2HaarU01.mat traceReal Matrix.trace
    change (if (240:ℝ)^2*(2-(∑ i:Fin 2,(1:Mat2) i i).re)<1 then _ else _) * _ ≠ 0
    simp [Fin.sum_univ_two,Matrix.one_apply]
  exact integral_pos_of_integrable_nonneg_nonzero hfc hfint hfpos hfone

theorem actual_identityPlaquette (x:Site n)(μ ν:Fin 4):
    plaquette (identityRaw n) x μ ν=(1:Mat2):=by
  unfold plaquette identityRaw
  change (1:Mat2)*1*star 1*star 1=1
  simp

theorem actual_A_identityDensity_pos (β:ℝ):0<gaugeDensity β (identityRaw n):=by
  unfold gaugeDensity
  apply Finset.prod_pos
  intro x hx
  apply Finset.prod_pos
  intro μ hμ
  apply Finset.prod_pos
  intro ν hν
  split
  · rw [actual_identityPlaquette,plaquetteWeight]
    exact mul_pos (Real.exp_pos _) actual_collar_identity_positive
  · norm_num

theorem actual_P_identityLift:Magnetic.lift (identityRaw n)=identityRaw (2*n):=by
  funext e
  simp [Magnetic.lift,identityRaw]

theorem actual_P_identityDensity_pos (β:ℝ):0<Magnetic.gaugeDensity β (identityRaw n):=by
  unfold Magnetic.gaugeDensity
  apply Finset.prod_pos
  intro x hx
  apply Finset.prod_pos
  intro μ hμ
  apply Finset.prod_pos
  intro ν hν
  split
  · rw [actual_P_identityLift,actual_identityPlaquette,plaquetteWeight]
    exact mul_pos (Real.exp_pos _) actual_collar_identity_positive
  · norm_num

theorem commonAdmission_open (β:ℝ):IsOpen (commonAdmission (n:=n) β):=
  (gaugeDensity_continuous β).isOpen_support.inter
    (LatticeDag.Periodic.gaugeDensity_continuous β).isOpen_support

theorem actual_commonAdmission_identity (β:ℝ):identityRaw n∈commonAdmission (n:=n) β:=
  ⟨(actual_A_identityDensity_pos β).ne',(actual_P_identityDensity_pos β).ne'⟩

theorem sameLaw_commonAdmission_mass_pos_of_reference
    (β:ℝ)(w:Config n→ℝ)(hw:Continuous w)(hw0:0≤w)(href:w (identityRaw n)≠0):
    0<∫ U in commonAdmission β,w U ∂linkMeasure n:=by
  letI : IsProbabilityMeasure (linkMeasure n):=by unfold linkMeasure;infer_instance
  have hhaar:Measure.IsOpenPosMeasure (gaugeHaar:Measure SU2):=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ:=gaugeHaar) Set.univ isCompact_univ
      (by rw [XuGap.ActualSU2HaarU01.haar_univ];norm_num)
  letI : ∀_ : Link n,Measure.IsOpenPosMeasure gaugeHaar:=fun _=>hhaar
  letI : Measure.IsOpenPosMeasure (linkMeasure n):=by
    unfold linkMeasure
    exact Measure.pi.isOpenPosMeasure _
  have hi:Integrable w ((linkMeasure n).restrict (commonAdmission β)):=
    (hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
  rw [integral_pos_iff_support_of_nonneg hw0 hi,
    Measure.restrict_apply hw.isOpen_support.measurableSet]
  exact IsOpen.measure_pos _ (hw.isOpen_support.inter (commonAdmission_open β))
    ⟨identityRaw n,href,actual_commonAdmission_identity β⟩

theorem actual_A_commonAdmission_mass_pos (β:ℝ):
    0<∫ U in commonAdmission β,gaugeDensity β U ∂linkMeasure n:=
  sameLaw_commonAdmission_mass_pos_of_reference β _ (gaugeDensity_continuous β)
    (actual_A_gaugeDensity_nonneg β) (actual_A_identityDensity_pos β).ne'

theorem actual_P_commonAdmission_mass_pos (β:ℝ):
    0<∫ U in commonAdmission β,Magnetic.gaugeDensity β U ∂linkMeasure n:=
  sameLaw_commonAdmission_mass_pos_of_reference β _ (LatticeDag.Periodic.gaugeDensity_continuous β)
    (actual_P_gaugeDensity_nonneg β) (actual_P_identityDensity_pos β).ne'

theorem actual_A_absVac_commonAdmission_mass_pos (β m:ℝ)
    (hf:vacuum (identityRaw n) m≠0):
    0<∫ U in commonAdmission β,AvacAbs β m U ∂linkMeasure n:=by
  apply sameLaw_commonAdmission_mass_pos_of_reference β _ (AvacAbs_continuous β m)
    (fun _=>norm_nonneg _)
  unfold AvacAbs
  rw [norm_ne_zero_iff]
  exact mul_ne_zero (by exact_mod_cast (actual_A_identityDensity_pos β).ne') hf

theorem actual_P_absVac_commonAdmission_mass_pos (β m:ℝ)
    (hf:Magnetic.berezin (identityRaw n) m 1≠0):
    0<∫ U in commonAdmission β,PvacAbs β m U ∂linkMeasure n:=by
  apply sameLaw_commonAdmission_mass_pos_of_reference β _ (PvacAbs_continuous β m)
    (fun _=>norm_nonneg _)
  unfold PvacAbs
  rw [norm_ne_zero_iff]
  exact mul_ne_zero (by exact_mod_cast (actual_P_identityDensity_pos β).ne') hf

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_commonAdmission_mass_pos
#print axioms B7ActualOldOriginalObsGauge.actual_P_commonAdmission_mass_pos
#print axioms B7ActualOldOriginalObsGauge.actual_A_absVac_commonAdmission_mass_pos
#print axioms B7ActualOldOriginalObsGauge.actual_P_absVac_commonAdmission_mass_pos
