import B7ActualOldAPMassContactSlopeIntegral432

/-! On the literal old A law only the complement of the true tighter
index cutoff can contribute to the massless contact. Quantitative
residual bound uses the true old first mass coefficient and full
original denominator, not the retained denominator. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap Recon.Flux MeasureTheory
open YM YM.CF YM.Lattice YM.CF.Cube YM.CF.Index.Section
open scoped Matrix

theorem oldAFullContact_eq_excluded432 (m B:Side)(e β a:ℝ)(b:Ample B e)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val):
    (∫ U,oldAContactWeight β a x U ∂linkMeasure (CSide m B).val)=
      ∫ U in (oldTightCutSet432 (CSide m B).val (e/2))ᶜ,
        oldAContactWeight β a x U ∂linkMeasure (CSide m B).val:=by
  let S:=oldTightCutSet432 (CSide m B).val (e/2)
  have hS:MeasurableSet S:=(oldTightCutSetClosed432 _).measurableSet
  have hz:(∫ U in S,oldAContactWeight β a x U ∂linkMeasure (CSide m B).val)=0:=by
    rw [←integral_indicator hS]
    exact oldNativeRestrictedContactIntegralZero432 m B e β a b x
  rw [←integral_add_compl hS (oldAContactWeight_integrable β a x),hz,zero_add]

theorem oldAFullContact_bound_excluded432 (m B:Side)(e β a:ℝ)(b:Ample B e)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val):
    ‖∫ U,oldAContactWeight β a x U ∂linkMeasure (CSide m B).val‖≤
      plusBudget a*(∫ U in (oldTightCutSet432 (CSide m B).val (e/2))ᶜ,
        oldAMassSlopeWeight β U ∂linkMeasure (CSide m B).val):=by
  rw [oldAFullContact_eq_excluded432 m B e β a b x]
  exact oldAContactSlope_integral (oldNativeIndexGeometry m B) β a x _

theorem oldAFullNormalizedContact_bound_excluded432 (m B:Side)(e β a:ℝ)(b:Ample B e)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site (CSide m B).val):
    ‖(∫ U,oldAContactWeight β a x U ∂linkMeasure (CSide m B).val)/
      (∫ U:Config (CSide m B).val,(gaugeDensity β U:ℂ)*vacuum U 0 ∂linkMeasure (CSide m B).val)‖≤
      (plusBudget a*(∫ U in (oldTightCutSet432 (CSide m B).val (e/2))ᶜ,
        oldAMassSlopeWeight β U ∂linkMeasure (CSide m B).val))/
        AZ (n:=(CSide m B).val) β 0:=by
  have hden:(∫ U:Config (CSide m B).val,(gaugeDensity β U:ℂ)*vacuum U 0 ∂linkMeasure (CSide m B).val)=
      (AZ (n:=(CSide m B).val) β 0:ℂ):=by
    calc
      _=∫ U:Config (CSide m B).val,(AvacAbs β 0 U:ℂ) ∂linkMeasure (CSide m B).val:=by
        apply integral_congr_ae
        exact ae_of_all _ (fun U=>actual_A_massless_physicalWeight_eq_abs (oldNativeIndexGeometry m B) β U)
      _=_:=by rw [integral_complex_ofReal];rfl
  rw [hden,norm_div,Complex.norm_real,Real.norm_eq_abs]
  change ‖∫ U,oldAContactWeight β a x U ∂linkMeasure (CSide m B).val‖ /
    |AZ (n:=(CSide m B).val) β 0|≤_
  have hp:0<AZ (n:=(CSide m B).val) β 0:=
    actual_A_Z_pos (oldNativeIndexGeometry m B) β 0 (by norm_num) (by norm_num)
  rw [abs_of_pos hp]
  exact div_le_div_of_nonneg_right (oldAFullContact_bound_excluded432 m B e β a b x) hp.le
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldAFullNormalizedContact_bound_excluded432
