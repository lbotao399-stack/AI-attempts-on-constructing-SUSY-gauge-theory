import B7ActualOldAPIndexTwoSet432
import B7ActualOldAPMassContactSlopeIntegral432

/-! Full original old A/P normalized massless contact residual bounded
by the respective actual index±2 first mass coefficient. No substitution
of common measure or assumption that these index sectors are absent. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap Recon.Flux MeasureTheory
open scoped Matrix

theorem oldAContactIndexTwo_integral_eq (g:Geometry)(β a:ℝ)(x:Site g.n):
    (∫ U,oldAContactWeight β a x U ∂linkMeasure g.n)=
      ∫ U in oldAIndexTwoSet g.n,oldAContactWeight β a x U ∂linkMeasure g.n:=by
  rw [←integral_indicator oldAIndexTwoSet_measurable]
  have he:(oldAIndexTwoSet g.n).indicator (oldAContactWeight β a x)=oldAContactWeight β a x:=by
    funext U
    by_cases h:U∈oldAIndexTwoSet g.n
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      by_contra hz
      exact h (oldAContactIndexTwo_support g β a U x (Ne.symm hz))
  rw [he]

theorem oldPContactIndexTwo_integral_eq (g:Geometry)(β a:ℝ)(x:Site g.n):
    (∫ U,oldPContactWeight β a x U ∂linkMeasure g.n)=
      ∫ U in oldPIndexTwoSet g.n,oldPContactWeight β a x U ∂linkMeasure g.n:=by
  rw [←integral_indicator oldPIndexTwoSet_measurable]
  have he:(oldPIndexTwoSet g.n).indicator (oldPContactWeight β a x)=oldPContactWeight β a x:=by
    funext U
    by_cases h:U∈oldPIndexTwoSet g.n
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      by_contra hz
      exact h (oldPContactIndexTwo_support g β a U x (Ne.symm hz))
  rw [he]

theorem oldAContactIndexTwo_normalized_bound (g:Geometry)(β a:ℝ)(x:Site g.n):
    ‖(∫ U,oldAContactWeight β a x U ∂linkMeasure g.n)/
      (∫ U:Config g.n,(gaugeDensity β U:ℂ)*vacuum U 0 ∂linkMeasure g.n)‖≤
      (plusBudget a*(∫ U in oldAIndexTwoSet g.n,oldAMassSlopeWeight β U ∂linkMeasure g.n))/AZ (n:=g.n) β 0:=by
  have hden:(∫ U:Config g.n,(gaugeDensity β U:ℂ)*vacuum U 0 ∂linkMeasure g.n)=(AZ (n:=g.n) β 0:ℂ):=by
    simp_rw [actual_A_massless_physicalWeight_eq_abs g β]
    rw [integral_complex_ofReal];rfl
  have hp:=actual_A_Z_pos g β 0 (by norm_num) (by norm_num)
  rw [hden,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,oldAContactIndexTwo_integral_eq g β a x]
  exact div_le_div_of_nonneg_right (oldAContactSlope_integral g β a x _) hp.le

theorem oldPContactIndexTwo_normalized_bound (g:Geometry)(β a:ℝ)(x:Site g.n):
    ‖(∫ U,oldPContactWeight β a x U ∂linkMeasure g.n)/
      (∫ U:Config g.n,(Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1 ∂linkMeasure g.n)‖≤
      (plusBudget a*(∫ U in oldPIndexTwoSet g.n,oldPMassSlopeWeight β U ∂linkMeasure g.n))/PZ (n:=g.n) β 0:=by
  have hden:(∫ U:Config g.n,(Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1 ∂linkMeasure g.n)=(PZ (n:=g.n) β 0:ℂ):=by
    simp_rw [actual_P_massless_physicalWeight_eq_abs g β]
    rw [integral_complex_ofReal];rfl
  have hp:=actual_P_Z_pos g β 0 (by norm_num) (by norm_num)
  rw [hden,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,oldPContactIndexTwo_integral_eq g β a x]
  exact div_le_div_of_nonneg_right (oldPContactSlope_integral g β a x _) hp.le

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldAContactIndexTwo_normalized_bound
#print axioms B7ActualOldOriginalObsGauge.oldPContactIndexTwo_normalized_bound
