import B7ActualOldOriginalAPFullPhysicalLikelihood432
import B7ActualOldOriginalAPSeamSurfaceCount432

/-! Exact physical full-law discrepancy factored through the original
common gauge bulk. Separate seam/Pfaffian factors retained even if zero;
no ratio or arbitrary replacement law. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap MeasureTheory
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

theorem actual_Aface_nonneg (β:ℝ)(U:Config n)(p:Face n):0≤Aface β U p:=by
  unfold Aface;split
  · exact actual_plaquetteWeight_nonneg _ _
  · norm_num

theorem actual_Pface_nonneg (β:ℝ)(U:Config n)(p:Face n):0≤Pface β U p:=by
  unfold Pface;split
  · exact actual_plaquetteWeight_nonneg _ _
  · norm_num

theorem actual_commonGaugeBulk_nonneg (β:ℝ)(U:Config n):0≤commonGaugeBulk β U:=by
  classical
  unfold commonGaugeBulk
  apply Finset.prod_nonneg
  intro p _;split
  · exact actual_Aface_nonneg β U p
  · norm_num

theorem actual_AseamGauge_nonneg (β:ℝ)(U:Config n):0≤AseamGauge β U:=by
  classical
  unfold AseamGauge
  apply Finset.prod_nonneg
  intro p _;split
  · norm_num
  · exact actual_Aface_nonneg β U p

theorem actual_PseamGauge_nonneg (β:ℝ)(U:Config n):0≤PseamGauge β U:=by
  classical
  unfold PseamGauge
  apply Finset.prod_nonneg
  intro p _;split
  · norm_num
  · exact actual_Pface_nonneg β U p

def AlawSeam (β m:ℝ)(U:Config n):ℝ:=AseamGauge β U*‖vacuum U m‖/AZ (n:=n) β m
def PlawSeam (β m:ℝ)(U:Config n):ℝ:=PseamGauge β U*‖Magnetic.berezin U m 1‖/PZ (n:=n) β m

theorem actual_A_law_exact_seamFactor (β m:ℝ)(U:Config n):Alaw β m U=commonGaugeBulk β U*AlawSeam β m U:=by
  unfold Alaw AvacAbs AlawSeam
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (actual_A_gaugeDensity_nonneg β U),actual_A_gaugeDensity_factor]
  ring

theorem actual_P_law_exact_seamFactor (β m:ℝ)(U:Config n):Plaw β m U=commonGaugeBulk β U*PlawSeam β m U:=by
  unfold Plaw PvacAbs PlawSeam
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (actual_P_gaugeDensity_nonneg β U),actual_P_gaugeDensity_factor]
  ring

theorem actual_AP_likelihood_exact_bulkFactor (β m:ℝ)(U:Config n):
    |Alaw β m U-Plaw β m U|=commonGaugeBulk β U* |AlawSeam β m U-PlawSeam β m U|:=by
  rw [actual_A_law_exact_seamFactor,actual_P_law_exact_seamFactor,←mul_sub,abs_mul,abs_of_nonneg (actual_commonGaugeBulk_nonneg β U)]

theorem actual_AP_likelihood_exact_bulkIntegral (β m:ℝ):
    (∫U,|Alaw β m U-Plaw β m U| ∂linkMeasure n)=
    ∫U,commonGaugeBulk β U* |AlawSeam β m U-PlawSeam β m U| ∂linkMeasure n:=by
  simp_rw [actual_AP_likelihood_exact_bulkFactor]

theorem actual_AP_full_physical_seamLikelihood_bound (g:Geometry)(β m:ℝ)(R:ℕ)(i j:Slot g.n)
    (hm:0≤m)(hm1:m≤1)(h:InteriorMargin (2*R) i.1):
    ‖(∫ U,(Alaw β m U:ℂ)*majoranaMatrix U m i j ∂linkMeasure g.n)-
      (∫ U,(Plaw β m U:ℂ)*Magnetic.majorana U m i j ∂linkMeasure g.n)‖≤
      (512 * |1-m| * qBound^R)*(∫ U,min (Alaw β m U) (Plaw β m U) ∂linkMeasure g.n)+
      ∫ U,commonGaugeBulk β U* |AlawSeam β m U-PlawSeam β m U| ∂linkMeasure g.n:=by
  rw [←actual_AP_likelihood_exact_bulkIntegral]
  exact actual_AP_full_physical_likelihood_bound g β m R i j hm hm1 h
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_likelihood_exact_bulkFactor
#print axioms B7ActualOldOriginalObsGauge.actual_AP_full_physical_seamLikelihood_bound
