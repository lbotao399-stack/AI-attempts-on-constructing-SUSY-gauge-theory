import B7ActualOldOriginalAPRawPureGaugeObstruction432

/-! Exact obstruction to identifying the original distinct measures on
identical raw configurations: A assigns positive mass to an open set
excluded by actual P collar. No volume-uniform lower bound claimed. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

def strongPBad (g:Geometry):Set (Config g.n):={U|1<‖(1:Mat2)-plaquette (Magnetic.lift U) (Magnetic.embed (badCorner g)) 0 2‖}

theorem strongPBad_open (g:Geometry):IsOpen (strongPBad g):=by
  have hc:Continuous (fun U:Config g.n=>plaquette (Magnetic.lift U) (Magnetic.embed (badCorner g)) 0 2):=
    (plaquette_continuous (Magnetic.embed (badCorner g)) 0 2).comp (LatticeDag.Periodic.lift_continuous (n:=g.n))
  exact isOpen_lt continuous_const (continuous_const.sub hc).norm

theorem strongPBad_contains_pureGauge (g:Geometry):rawPureGauge (specialGauge g)∈strongPBad g:=by
  change 1<‖(1:Mat2)-plaquette (Magnetic.lift (rawPureGauge (specialGauge g))) (Magnetic.embed (badCorner g)) 0 2‖
  rw [specialGauge_magnetic_seam_matrix,sub_neg_eq_add,
    show (1:Mat2)+1=(2:ℂ) • (1:Mat2) by norm_num [two_smul],norm_smul,norm_one]
  norm_num

theorem strongPBad_P_density_zero (g:Geometry)(β:ℝ)(U:Config g.n)(h:U∈strongPBad g):
    Magnetic.gaugeDensity β U=0:=by
  by_contra hn
  have hh:=actual_P_nonzero_ne_allFaces β U hn (badCorner g,0,2)
  unfold Pface at hh
  rw [if_pos (by decide : (0:Fin 4)<2)] at hh
  unfold plaquetteWeight at hh
  have hc:=right_ne_zero_of_mul hh
  rw [←plaquette_group_matrix] at hc
  have hb:=collar_chord_lt _ hc
  rw [plaquette_group_matrix] at hb
  change 1<‖(1:Mat2)-plaquette (Magnetic.lift U) (Magnetic.embed (badCorner g)) 0 2‖ at h
  linarith

theorem actual_A_positiveMass_discarded_probability_pos (g:Geometry)(β m:ℝ)(hm:0<m)(hm1:m≤1):
    0<∫U in (commonAdmission β)ᶜ,Alaw β m U ∂linkMeasure g.n:=by
  letI:IsProbabilityMeasure (linkMeasure g.n):=by unfold linkMeasure;infer_instance
  have hhaar:Measure.IsOpenPosMeasure (gaugeHaar:Measure SU2):=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ:=gaugeHaar) Set.univ isCompact_univ
      (by rw [XuGap.ActualSU2HaarU01.haar_univ];norm_num)
  letI : ∀_ : Link g.n,Measure.IsOpenPosMeasure gaugeHaar:=fun _=>hhaar
  letI : Measure.IsOpenPosMeasure (linkMeasure g.n):=by unfold linkMeasure;exact Measure.pi.isOpenPosMeasure _
  have hc:=Alaw_continuous (n:=g.n) β m
  have h0:∀U:Config g.n,0≤Alaw β m U:=fun U=>Alaw_nonneg g β m U hm.le hm1
  have hi:Integrable (Alaw (n:=g.n) β m) ((linkMeasure g.n).restrict (commonAdmission β)ᶜ):=
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict
  rw [integral_pos_iff_support_of_nonneg h0 hi,Measure.restrict_apply hc.isOpen_support.measurableSet]
  have hB:strongPBad g⊆(commonAdmission (n:=g.n) β)ᶜ:=by
    intro U hU hS
    exact hS.2 (strongPBad_P_density_zero g β U hU)
  have hp:0<(linkMeasure g.n) (Function.support (Alaw (n:=g.n) β m)∩strongPBad g):=
    IsOpen.measure_pos _ (hc.isOpen_support.inter (strongPBad_open g))
      ⟨rawPureGauge (specialGauge g),(actual_A_law_pos_onAdmission g β m _ hm hm1 (rawPureGauge_A_density_pos β _).ne').ne',strongPBad_contains_pureGauge g⟩
  exact hp.trans_le (measure_mono (fun U hU=>⟨hU.1,hB hU.2⟩))
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.strongPBad_P_density_zero
#print axioms B7ActualOldOriginalObsGauge.actual_A_positiveMass_discarded_probability_pos
