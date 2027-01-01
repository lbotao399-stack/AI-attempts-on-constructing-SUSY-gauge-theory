import B7ActualOldAPGlobalPlusMassSlope432
import B7ActualOldAPPositiveIndexSlopeIntegral432

/-! Exact old original positive-chiral spatially summed and averaged
contact: own index+2 first mass coefficient, with the actual full
original normalization and physical site cardinal. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap Recon.Flux MeasureTheory
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem old_site_card (n:ℕ)[NeZero n]:Fintype.card (Site n)=n^4:=by
  rw [Fintype.card_congr (siteOrder n),Fintype.card_fin]
  ring

theorem oldAContactSpatialWeight_eq (g:Geometry)(β a:ℝ)(U:Config g.n):
    (∑x:Site g.n,oldAContactWeight β a x U)=
      (plusScale a)^2*(oldAPosIndexTwoSet g.n).indicator
        (fun U=>(gaugeDensity β U:ℂ)*oldMassVacSlope (overlap U)) U:=by
  by_cases hs:U∈oldAPosIndexTwoSet g.n
  · rw [Set.indicator_of_mem hs]
    unfold oldAContactWeight
    rw [←Finset.mul_sum]
    by_cases h:gaugeDensity β U=0
    · simp [h]
    · have hi:((chir:Op g.n)*(1-overlap U)).trace=2:=
        (oldAIndexExtension_eq β U h).symm.trans hs
      rw [actual_A_contact_sum_index_two g β a U h hi]
      ring
  · rw [Set.indicator_of_notMem hs,mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    by_contra hn
    exact hs (oldAContactPosIndexTwo_support g β a U x hn)

theorem oldPContactSpatialWeight_eq (g:Geometry)(β a:ℝ)(U:Config g.n):
    (∑x:Site g.n,oldPContactWeight β a x U)=
      (plusScale a)^2*(oldPPosIndexTwoSet g.n).indicator
        (fun U=>(Magnetic.gaugeDensity β U:ℂ)*oldMassVacSlope (Magnetic.overlap U)) U:=by
  by_cases hs:U∈oldPPosIndexTwoSet g.n
  · rw [Set.indicator_of_mem hs]
    unfold oldPContactWeight
    rw [←Finset.mul_sum]
    by_cases h:Magnetic.gaugeDensity β U=0
    · simp [h]
    · have hi:((chir:Op g.n)*(1-Magnetic.overlap U)).trace=2:=
        (oldPIndexExtension_eq β U h).symm.trans hs
      rw [actual_P_contact_sum_index_two g β a U h hi]
      ring
  · rw [Set.indicator_of_notMem hs,mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    by_contra hn
    exact hs (oldPContactPosIndexTwo_support g β a U x hn)

theorem oldAContactSpatialIntegral_eq (g:Geometry)(β a:ℝ):
    (∫U,∑x:Site g.n,oldAContactWeight β a x U ∂linkMeasure g.n)=
      (plusScale a)^2*(∫U in oldAPosIndexTwoSet g.n,
        (gaugeDensity β U:ℂ)*oldMassVacSlope (overlap U) ∂linkMeasure g.n):=by
  simp_rw [oldAContactSpatialWeight_eq g β a]
  rw [integral_const_mul,integral_indicator oldAPosIndexTwoSet_measurable]

theorem oldPContactSpatialIntegral_eq (g:Geometry)(β a:ℝ):
    (∫U,∑x:Site g.n,oldPContactWeight β a x U ∂linkMeasure g.n)=
      (plusScale a)^2*(∫U in oldPPosIndexTwoSet g.n,
        (Magnetic.gaugeDensity β U:ℂ)*oldMassVacSlope (Magnetic.overlap U) ∂linkMeasure g.n):=by
  simp_rw [oldPContactSpatialWeight_eq g β a]
  rw [integral_const_mul,integral_indicator oldPPosIndexTwoSet_measurable]

theorem oldAContactSpatialAverage_normalized_bound (g:Geometry)(β a:ℝ):
    ‖(∫U,∑x:Site g.n,oldAContactWeight β a x U ∂linkMeasure g.n)/
      (∫ U:Config g.n,(gaugeDensity β U:ℂ)*vacuum U 0 ∂linkMeasure g.n)/
      (Fintype.card (Site g.n):ℂ)‖≤
      (‖(plusScale a)^2‖*(∫U in oldAPosIndexTwoSet g.n,oldAMassSlopeWeight β U ∂linkMeasure g.n))/
        AZ (n:=g.n) β 0/(g.n:ℝ)^4:=by
  have hden:(∫ U:Config g.n,(gaugeDensity β U:ℂ)*vacuum U 0 ∂linkMeasure g.n)=(AZ (n:=g.n) β 0:ℂ):=by
    simp_rw [actual_A_massless_physicalWeight_eq_abs g β]
    rw [integral_complex_ofReal];rfl
  have hp:=actual_A_Z_pos g β 0 (by norm_num) (by norm_num)
  rw [oldAContactSpatialIntegral_eq g β a,hden,norm_div,norm_div,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,old_site_card,Complex.norm_natCast,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ hp.le
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact norm_integral_le_integral_norm _

theorem oldPContactSpatialAverage_normalized_bound (g:Geometry)(β a:ℝ):
    ‖(∫U,∑x:Site g.n,oldPContactWeight β a x U ∂linkMeasure g.n)/
      (∫ U:Config g.n,(Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1 ∂linkMeasure g.n)/
      (Fintype.card (Site g.n):ℂ)‖≤
      (‖(plusScale a)^2‖*(∫U in oldPPosIndexTwoSet g.n,oldPMassSlopeWeight β U ∂linkMeasure g.n))/
        PZ (n:=g.n) β 0/(g.n:ℝ)^4:=by
  have hden:(∫ U:Config g.n,(Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 1 ∂linkMeasure g.n)=(PZ (n:=g.n) β 0:ℂ):=by
    simp_rw [actual_P_massless_physicalWeight_eq_abs g β]
    rw [integral_complex_ofReal];rfl
  have hp:=actual_P_Z_pos g β 0 (by norm_num) (by norm_num)
  rw [oldPContactSpatialIntegral_eq g β a,hden,norm_div,norm_div,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,old_site_card,Complex.norm_natCast,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply div_le_div_of_nonneg_right _ hp.le
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact norm_integral_le_integral_norm _

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldAContactSpatialAverage_normalized_bound
#print axioms B7ActualOldOriginalObsGauge.oldPContactSpatialAverage_normalized_bound
