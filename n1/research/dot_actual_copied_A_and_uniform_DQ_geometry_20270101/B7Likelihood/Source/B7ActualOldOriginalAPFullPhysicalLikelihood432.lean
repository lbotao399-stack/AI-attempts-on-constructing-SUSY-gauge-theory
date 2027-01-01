import B7ActualOldOriginalAPPhysicalLaws432

/-! Full separately normalized original physical laws, both from actual
finite Haar measures. The exact L1 density defect remains explicit. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SourceWellDefinedU01 XuGap.ActualU1AdmittedPolarityU01
open LatticeGap MeasureTheory
open scoped Matrix
variable {n:ℕ}[NeZero n]

theorem actual_A_weighted_kernel_continuous (β m:ℝ)(i j:Slot n):
    Continuous (fun U:Config n=>(Alaw β m U:ℂ)*majoranaMatrix U m i j):=by
  have he: (fun U:Config n=>(Alaw β m U:ℂ)*majoranaMatrix U m i j)=
      (fun U:Config n=>(Alaw β m U:ℂ)*majoranaExtension U m i j):=by
    funext U
    by_cases h:gaugeDensity β U=0
    · rw [Alaw_zero_of_outside β m U h];simp
    · rw [majoranaExtension_eq_actual β m U (actual_slack_admitted β U h)]
  rw [he]
  exact (Complex.continuous_ofReal.comp (Alaw_continuous β m)).mul
    ((continuous_apply j).comp ((continuous_apply i).comp (majoranaExtension_continuous m)))

theorem actual_P_weighted_kernel_continuous (β m:ℝ)(i j:Slot n):
    Continuous (fun U:Config n=>(Plaw β m U:ℂ)*Magnetic.majorana U m i j):=by
  have he:(fun U:Config n=>(Plaw β m U:ℂ)*Magnetic.majorana U m i j)=
      (fun U:Config n=>(Plaw β m U:ℂ)*LatticeDag.Periodic.extension U m i j):=by
    funext U
    by_cases h:Magnetic.gaugeDensity β U=0
    · rw [Plaw_zero_of_outside β m U h];simp
    · rw [LatticeDag.Periodic.extension_eq h m]
  rw [he]
  exact (Complex.continuous_ofReal.comp (Plaw_continuous β m)).mul
    ((continuous_apply j).comp ((continuous_apply i).comp (LatticeDag.Periodic.extension_continuous m)))

theorem actual_A_physicalWeight_eq_abs_interval (g:Geometry)(β m:ℝ)(U:Config g.n)(hm:0≤m)(hm1:m≤1):
    (gaugeDensity β U:ℂ)*vacuum U m=(AvacAbs β m U:ℂ):=by
  rcases eq_or_lt_of_le hm with h|h
  · subst m;exact actual_A_massless_physicalWeight_eq_abs g β U
  · exact actual_A_physicalWeight_eq_abs g β m U h hm1

theorem actual_P_physicalWeight_eq_abs_interval (g:Geometry)(β m:ℝ)(U:Config g.n)(hm:0≤m)(hm1:m≤1):
    (Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U m 1=(PvacAbs β m U:ℂ):=by
  rcases eq_or_lt_of_le hm with h|h
  · subst m;exact actual_P_massless_physicalWeight_eq_abs g β U
  · exact actual_P_physicalWeight_eq_abs g β m U h hm1

theorem actual_A_law_is_original_normalized (g:Geometry)(β m:ℝ)(U:Config g.n)(hm:0≤m)(hm1:m≤1):
    (Alaw β m U:ℂ)=((gaugeDensity β U:ℂ)*vacuum U m)/
      (∫ V,(gaugeDensity β V:ℂ)*vacuum V m ∂linkMeasure g.n):=by
  simp_rw [actual_A_physicalWeight_eq_abs_interval g β m _ hm hm1]
  rw [integral_complex_ofReal]
  unfold Alaw AZ;push_cast;rfl

theorem actual_P_law_is_original_normalized (g:Geometry)(β m:ℝ)(U:Config g.n)(hm:0≤m)(hm1:m≤1):
    (Plaw β m U:ℂ)=((Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U m 1)/
      (∫ V,(Magnetic.gaugeDensity β V:ℂ)*Magnetic.berezin V m 1 ∂linkMeasure g.n):=by
  simp_rw [actual_P_physicalWeight_eq_abs_interval g β m _ hm hm1]
  rw [integral_complex_ofReal]
  unfold Plaw PZ;push_cast;rfl

theorem actual_AP_full_physical_likelihood_bound (g:Geometry)(β m:ℝ)(R:ℕ)(i j:Slot g.n)
    (hm:0≤m)(hm1:m≤1)(h:InteriorMargin (2*R) i.1):
    ‖(∫ U,(Alaw β m U:ℂ)*majoranaMatrix U m i j ∂linkMeasure g.n)-
      (∫ U,(Plaw β m U:ℂ)*Magnetic.majorana U m i j ∂linkMeasure g.n)‖≤
      (512 * |1-m| * qBound^R)*(∫ U,min (Alaw β m U) (Plaw β m U) ∂linkMeasure g.n)+
      ∫ U,|Alaw β m U-Plaw β m U| ∂linkMeasure g.n:=by
  letI:IsFiniteMeasure (linkMeasure g.n):=by unfold linkMeasure;infer_instance
  let A:=fun U:Config g.n=>(Alaw β m U:ℂ)*majoranaMatrix U m i j
  let P:=fun U:Config g.n=>(Plaw β m U:ℂ)*Magnetic.majorana U m i j
  let w:=fun U:Config g.n=>min (Alaw β m U) (Plaw β m U)
  let d:=fun U:Config g.n=>|Alaw β m U-Plaw β m U|
  let C:ℝ:=512 * |1-m| * qBound^R
  have hiA:Integrable A (linkMeasure g.n):=(actual_A_weighted_kernel_continuous β m i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiP:Integrable P (linkMeasure g.n):=(actual_P_weighted_kernel_continuous β m i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiw:Integrable w (linkMeasure g.n):=((Alaw_continuous β m).min (Plaw_continuous β m)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hid:Integrable d (linkMeasure g.n):=((Alaw_continuous β m).sub (Plaw_continuous β m)).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ‖(∫ U,A U ∂linkMeasure g.n)-(∫ U,P U ∂linkMeasure g.n)‖≤C*(∫ U,w U ∂linkMeasure g.n)+∫U,d U ∂linkMeasure g.n
  rw [←integral_sub hiA hiP]
  calc
    _≤∫ U,‖A U-P U‖ ∂linkMeasure g.n:=norm_integral_le_integral_norm _
    _≤∫ U,C*w U+d U ∂linkMeasure g.n:=integral_mono_ae (hiA.sub hiP).norm ((hiw.const_mul C).add hid)
      (ae_of_all _ fun U=>actual_physical_likelihood_pointwise g β m R U i j hm hm1 h)
    _=_:=by rw [integral_add (hiw.const_mul C) hid,integral_const_mul]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_law_is_original_normalized
#print axioms B7ActualOldOriginalObsGauge.actual_P_law_is_original_normalized
#print axioms B7ActualOldOriginalObsGauge.actual_AP_full_physical_likelihood_bound
