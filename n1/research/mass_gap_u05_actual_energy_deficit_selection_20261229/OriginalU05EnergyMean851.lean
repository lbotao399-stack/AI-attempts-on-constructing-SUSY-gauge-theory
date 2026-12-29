import XuGap.OriginalU05ZeroEnergyDeficit851
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Original Vacuum energy Eq24: uniform positive trace coefficient
 and vanishing negative part yield vanishing full absolute energy
 density, using the same signed energy, not an absolute replacement. -/
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap.NativeSchwartz
variable {A:Type} [MeasurableSpace A] (μ:Measure A)
 (e κ:A→ℝ) {a b U:ℝ} (ha:0<a)
 (hk:∀ᵐ x ∂μ,a≤κ x ∧ κ x≤b)
 (he:Integrable e μ)
 (hke:Integrable (fun x=>κ x*e x) μ)
 (hkn:Integrable (fun x=>κ x*max (-e x) 0) μ)
 (hU:|∫ x,4*κ x*e x ∂μ|≤U)

include hk he hke hkn hU ha in
theorem originalU05Energy_abs_from_signed851:
    (∫ x,|e x| ∂μ)≤U/(4*a)+(1+b/a)*(∫ x,max (-e x) 0 ∂μ):=by
  have hn:Integrable (fun x=>max (-e x) 0) μ:=he.neg.sup (integrable_zero A ℝ μ)
  have hp:Integrable (fun x=>max (e x) 0) μ:=he.sup (integrable_zero A ℝ μ)
  have hkp:Integrable (fun x=>κ x*max (e x) 0) μ:=by
    convert hke.add hkn using 1
    funext x
    change κ x*max (e x) 0=κ x*e x+κ x*max (-e x) 0
    rw [←mul_add]
    congr 1
    by_cases h:0≤e x
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · have hh:e x≤0:=le_of_not_ge h
      simp [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)]
  have hpBound: a*(∫ x,max (e x) 0 ∂μ)≤∫ x,κ x*max (e x) 0 ∂μ:=by
    rw [←integral_const_mul]
    apply integral_mono_ae (hp.const_mul a) hkp
    filter_upwards [hk] with x hx
    exact mul_le_mul_of_nonneg_right hx.1 (le_max_right _ _)
  have hnBound:(∫ x,κ x*max (-e x) 0 ∂μ)≤b*(∫ x,max (-e x) 0 ∂μ):=by
    rw [←integral_const_mul]
    apply integral_mono_ae hkn (hn.const_mul b)
    filter_upwards [hk] with x hx
    exact mul_le_mul_of_nonneg_right hx.2 (le_max_right _ _)
  have hpi:(∫ x,κ x*max (e x) 0 ∂μ)=(∫ x,κ x*e x ∂μ)+∫ x,κ x*max (-e x) 0 ∂μ:=by
    rw [←integral_add hke hkn]
    apply integral_congr_ae
    filter_upwards with x
    rw [←mul_add]
    congr 1
    by_cases h:0≤e x
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · have hh:e x≤0:=le_of_not_ge h
      simp [max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)]
  have hUn:4*(∫ x,κ x*e x ∂μ)≤U:=by
    have hq: (∫ x,4*κ x*e x ∂μ)=4*(∫ x,κ x*e x ∂μ):=by
      simp_rw [mul_assoc]
      exact integral_const_mul _ _
    rw [hq] at hU
    exact (le_abs_self _).trans hU
  have hA:(∫ x,|e x| ∂μ)=(∫ x,max (e x) 0 ∂μ)+∫ x,max (-e x) 0 ∂μ:=by
    rw [←integral_add hp hn]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h:0≤e x
    · simp [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · have hh:e x≤0:=le_of_not_ge h
      simp [abs_of_nonpos hh,max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)]
  rw [hpi] at hpBound
  rw [hA]
  have hscaled:a*(U/(4*a)+(1+b/a)*(∫ x,max (-e x) 0 ∂μ))=
      U/4+(a+b)*(∫ x,max (-e x) 0 ∂μ):=by
    field_simp [ha.ne']
    ring
  apply le_of_mul_le_mul_left _ ha
  rw [hscaled,mul_add]
  linarith

#print axioms XuGap.NativeSchwartz.originalU05Energy_abs_from_signed851
end XuGap.NativeSchwartz
