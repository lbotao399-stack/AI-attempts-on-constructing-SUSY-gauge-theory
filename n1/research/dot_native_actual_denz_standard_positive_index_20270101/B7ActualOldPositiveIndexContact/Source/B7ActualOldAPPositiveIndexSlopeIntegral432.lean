import B7ActualOldAPContactMinusIndexZero432
import B7ActualOldAPIndexTwoMassSlopeIntegral432

/-! The positive-chiral contact uses only the actual index+2 residual
sector in each own original law. The index−2 sector is absent
pointwise from this insertion, not from the gauge measure. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap Recon.Flux MeasureTheory
open scoped Matrix
variable {n:ℕ}[NeZero n]

def oldAPosIndexTwoSet (n:ℕ)[NeZero n]:Set (Config n):={U|oldAIndexExtension U=2}
def oldPPosIndexTwoSet (n:ℕ)[NeZero n]:Set (Config n):={U|oldPIndexExtension U=2}

theorem oldAPosIndexTwoSet_measurable:MeasurableSet (oldAPosIndexTwoSet n):=
  (isClosed_eq oldAIndexExtension_continuous continuous_const).measurableSet

theorem oldPPosIndexTwoSet_measurable:MeasurableSet (oldPPosIndexTwoSet n):=
  (isClosed_eq oldPIndexExtension_continuous continuous_const).measurableSet

theorem oldAContactPosIndexTwo_support (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n):
    oldAContactWeight β a x U≠0→U∈oldAPosIndexTwoSet g.n:=by
  intro hn
  unfold oldAContactWeight at hn
  have h:gaugeDensity β U≠0:=by intro hz;exact hn (by simp [hz])
  have hN:berezin U 0 (oldPlusContact a x)≠0:=by intro hz;exact hn (by simp [hz])
  change oldAIndexExtension U=2
  rw [oldAIndexExtension_eq β U h]
  rcases (actual_A_contact_nonzero_index_two g β a U x h hN).2 with hh|hh
  · exact hh
  · exact (hN (actual_A_contact_minus_index_zero g β a U x h hh)).elim

theorem oldPContactPosIndexTwo_support (g:Geometry)(β a:ℝ)(U:Config g.n)(x:Site g.n):
    oldPContactWeight β a x U≠0→U∈oldPPosIndexTwoSet g.n:=by
  intro hn
  unfold oldPContactWeight at hn
  have h:Magnetic.gaugeDensity β U≠0:=by intro hz;exact hn (by simp [hz])
  have hN:Magnetic.berezin U 0 (oldPlusContact a x)≠0:=by intro hz;exact hn (by simp [hz])
  change oldPIndexExtension U=2
  rw [oldPIndexExtension_eq β U h]
  rcases (actual_P_contact_nonzero_index_two g β a U x h hN).2 with hh|hh
  · exact hh
  · exact (hN (actual_P_contact_minus_index_zero g β a U x h hh)).elim

theorem oldAContactPosIndexTwo_integral_eq (g:Geometry)(β a:ℝ)(x:Site g.n):
    (∫ U,oldAContactWeight β a x U ∂linkMeasure g.n)=
      ∫ U in oldAPosIndexTwoSet g.n,oldAContactWeight β a x U ∂linkMeasure g.n:=by
  rw [←integral_indicator oldAPosIndexTwoSet_measurable]
  have he:(oldAPosIndexTwoSet g.n).indicator (oldAContactWeight β a x)=oldAContactWeight β a x:=by
    funext U
    by_cases h:U∈oldAPosIndexTwoSet g.n
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      by_contra hz
      exact h (oldAContactPosIndexTwo_support g β a U x (Ne.symm hz))
  rw [he]

theorem oldPContactPosIndexTwo_integral_eq (g:Geometry)(β a:ℝ)(x:Site g.n):
    (∫ U,oldPContactWeight β a x U ∂linkMeasure g.n)=
      ∫ U in oldPPosIndexTwoSet g.n,oldPContactWeight β a x U ∂linkMeasure g.n:=by
  rw [←integral_indicator oldPPosIndexTwoSet_measurable]
  have he:(oldPPosIndexTwoSet g.n).indicator (oldPContactWeight β a x)=oldPContactWeight β a x:=by
    funext U
    by_cases h:U∈oldPPosIndexTwoSet g.n
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      by_contra hz
      exact h (oldPContactPosIndexTwo_support g β a U x (Ne.symm hz))
  rw [he]

theorem oldAContactPosIndexTwo_normalized_bound (g:Geometry)(β a:ℝ)(x:Site g.n):
    ‖(∫ U,oldAContactWeight β a x U ∂linkMeasure g.n)/
      (∫ U:Config g.n,(gaugeDensity β U:ℂ)*vacuum U 0 ∂linkMeasure g.n)‖≤
      (plusBudget a*(∫ U in oldAPosIndexTwoSet g.n,oldAMassSlopeWeight β U ∂linkMeasure g.n))/AZ (n:=g.n) β 0:=by
  have hden:(∫ U:Config g.n,(gaugeDensity β U:ℂ)*vacuum U 0 ∂linkMeasure g.n)=(AZ (n:=g.n) β 0:ℂ):=by
    simp_rw [actual_A_massless_physicalWeight_eq_abs g β]
    rw [integral_complex_ofReal];rfl
  have hp:=actual_A_Z_pos g β 0 (by norm_num) (by norm_num)
  rw [hden,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,oldAContactPosIndexTwo_integral_eq g β a x]
  exact div_le_div_of_nonneg_right (oldAContactSlope_integral g β a x _) hp.le

theorem oldPContactPosIndexTwo_normalized_bound (g:Geometry)(β a:ℝ)(x:Site g.n):
    ‖(∫ U,oldPContactWeight β a x U ∂linkMeasure g.n)/
      (∫ U:Config g.n,(Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1 ∂linkMeasure g.n)‖≤
      (plusBudget a*(∫ U in oldPPosIndexTwoSet g.n,oldPMassSlopeWeight β U ∂linkMeasure g.n))/PZ (n:=g.n) β 0:=by
  have hden:(∫ U:Config g.n,(Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1 ∂linkMeasure g.n)=(PZ (n:=g.n) β 0:ℂ):=by
    simp_rw [actual_P_massless_physicalWeight_eq_abs g β]
    rw [integral_complex_ofReal];rfl
  have hp:=actual_P_Z_pos g β 0 (by norm_num) (by norm_num)
  rw [hden,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,oldPContactPosIndexTwo_integral_eq g β a x]
  exact div_le_div_of_nonneg_right (oldPContactSlope_integral g β a x _) hp.le

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldAContactPosIndexTwo_normalized_bound
#print axioms B7ActualOldOriginalObsGauge.oldPContactPosIndexTwo_normalized_bound
