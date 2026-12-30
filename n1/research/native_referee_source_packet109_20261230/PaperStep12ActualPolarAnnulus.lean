import PaperStep12ActualAngularIntegrals

/-! Actual four-dimensional polar decomposition of the normalized
continuum annulus trace itself, using the native Haar measure
and actual radial cutoff. The omitted point 0 has zero Haar mass. -/
noncomputable section
open MeasureTheory Set Metric intervalIntegral
open scoped ENNReal
namespace Paper.Step12ActualPolarAnnulus
open Paper.Step12SphereMeasure Paper.Step12SphereInvariance
open Paper.Step12SphereSecondMoments Paper.Step12ActualMeasuredSlope
open Paper.Step12ActualAngularIntegrals

abbrev Punctured := ({(0:E)}ᶜ : Set E)

def radial (a b r:ℝ):ℝ := (Ioc a b).indicator (fun x=>x^(-4:ℤ)) r

theorem radial_integral (a b:ℝ) (ha:0<a) (hab:a≤b):
    (∫ r:Ioi (0:ℝ),radial a b r.val ∂Measure.volumeIoiPow 3)=Real.log (b/a):=by
  have hb:0<b:=ha.trans_le hab
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi
      (fun r:ℝ=>Real.toNNReal (r^3) • radial a b r)]
    have h:(∀ r∈Ioi (0:ℝ),Real.toNNReal (r^3) • radial a b r =
        (Ioc a b).indicator (fun x:ℝ=>1/x) r):=by
      intro r hr
      have hp:0<r:=hr
      rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hp.le 3)]
      unfold radial
      by_cases hmem:r∈Ioc a b
      · rw [indicator_of_mem hmem,indicator_of_mem hmem,smul_eq_mul,zpow_neg]
        norm_num
        field_simp [hp.ne']
      · rw [indicator_of_notMem hmem,indicator_of_notMem hmem,smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi h]
    rw [setIntegral_indicator measurableSet_Ioc,
      show Ioi (0:ℝ) ∩ Ioc a b=Ioc a b from inter_eq_right.mpr (fun r hr=>ha.trans hr.1),
      ←integral_of_le hab,integral_one_div_of_pos ha hb]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- The actual full continuum integrand on the nonzero radial chart. -/
def polarAnnulus (g:S→ℝ) (a b:ℝ) (u:Punctured):ℝ :=
  let p:=homeomorphUnitSphereProd E u
  g p.1*radial a b p.2.val

theorem actual_polar_integral (g:S→ℝ) (a b:ℝ) (ha:0<a) (hab:a≤b):
    (∫ u:Punctured,polarAnnulus g a b u ∂((volume:Measure E).comap Subtype.val))=
    (∫ w:S,g w ∂(volume:Measure E).toSphere)*Real.log (b/a):=by
  have h:MeasurePreserving (homeomorphUnitSphereProd E)
      ((volume:Measure E).comap Subtype.val)
      ((volume:Measure E).toSphere.prod (Measure.volumeIoiPow 3)):=by
    simpa using (volume:Measure E).measurePreserving_homeomorphUnitSphereProd
  calc
    _=∫ p:S×Ioi (0:ℝ),g p.1*radial a b p.2.val
         ∂((volume:Measure E).toSphere.prod (Measure.volumeIoiPow 3)):=by
      exact h.integral_comp (Homeomorph.measurableEmbedding _)
        (fun p:S×Ioi (0:ℝ)=>g p.1*radial a b p.2.val)
    _=(∫ w:S,g w ∂(volume:Measure E).toSphere)*
        (∫ r:Ioi (0:ℝ),radial a b r.val ∂Measure.volumeIoiPow 3):=
      integral_prod_mul (μ:=(volume:Measure E).toSphere) (ν:=Measure.volumeIoiPow 3)
        g (fun r:Ioi (0:ℝ)=>radial a b r.val)
    _=_:=by rw [radial_integral a b ha hab]

/-- Divide the actual Euclidean d⁴k integral by (2π)^4. Both
genuine angular and radial normalizations are now in this identity. -/
theorem normalized_polar_integral (g:S→ℝ) (a b:ℝ) (ha:0<a) (hab:a≤b):
    (∫ u:Punctured,polarAnnulus g a b u ∂((volume:Measure E).comap Subtype.val))/(2*Real.pi)^4=
    avg g*normalizedRadial*Real.log (b/a):=by
  rw [actual_polar_integral g a b ha hab]
  unfold avg normalizedRadial
  rw [actual_area]
  field_simp [Real.pi_ne_zero]

end Paper.Step12ActualPolarAnnulus
#print axioms Paper.Step12ActualPolarAnnulus.radial_integral
#print axioms Paper.Step12ActualPolarAnnulus.actual_polar_integral
#print axioms Paper.Step12ActualPolarAnnulus.normalized_polar_integral
