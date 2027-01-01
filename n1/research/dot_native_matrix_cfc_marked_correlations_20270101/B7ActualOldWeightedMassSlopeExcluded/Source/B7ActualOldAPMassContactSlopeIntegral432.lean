import B7ActualOldAPWeightedMassSlopeContinuous432
import B7ActualOldNativeRestrictedNormalizedContact432

/-! Actual normalized old massless contact residual bounded by the
original first mass coefficient, with tight old A cutoff removed exactly. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap Recon.Flux MeasureTheory
open YM YM.CF YM.Lattice YM.CF.Cube YM.CF.Index.Section
open scoped Matrix
variable {n:ℕ}[NeZero n]

def oldAContactWeight (β a:ℝ)(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(U:Config n):ℂ:=
  (gaugeDensity β U:ℂ)*berezin U 0 (oldPlusContact a x)

def oldPContactWeight (β a:ℝ)(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(U:Config n):ℂ:=
  (Magnetic.gaugeDensity β U:ℂ)*Magnetic.berezin U 0 (oldPlusContact a x)

def oldAMassSlopeWeight (β:ℝ)(U:Config n):ℝ:=‖(gaugeDensity β U:ℂ)*oldMassVacSlope (overlap U)‖
def oldPMassSlopeWeight (β:ℝ)(U:Config n):ℝ:=‖(Magnetic.gaugeDensity β U:ℂ)*oldMassVacSlope (Magnetic.overlap U)‖

theorem oldAContactWeight_integrable (β a:ℝ)(x:XuGap.ActualFiniteSU2OverlapU01.Site n):
    Integrable (oldAContactWeight β a x) (linkMeasure n):=by
  letI:IsFiniteMeasure (linkMeasure n):=by unfold linkMeasure;infer_instance
  exact (LatticeDag.Compact.berezin_continuous β 0 (oldPlusContact a x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem oldPContactWeight_integrable (β a:ℝ)(x:XuGap.ActualFiniteSU2OverlapU01.Site n):
    Integrable (oldPContactWeight β a x) (linkMeasure n):=by
  letI:IsFiniteMeasure (linkMeasure n):=by unfold linkMeasure;infer_instance
  exact (LatticeDag.Periodic.berezin_continuous β 0 (oldPlusContact a x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem oldAMassSlopeWeight_integrable (β:ℝ):Integrable (oldAMassSlopeWeight (n:=n) β) (linkMeasure n):=by
  letI:IsFiniteMeasure (linkMeasure n):=by unfold linkMeasure;infer_instance
  exact (actual_A_weighted_massSlope_continuous β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem oldPMassSlopeWeight_integrable (β:ℝ):Integrable (oldPMassSlopeWeight (n:=n) β) (linkMeasure n):=by
  letI:IsFiniteMeasure (linkMeasure n):=by unfold linkMeasure;infer_instance
  exact (actual_P_weighted_massSlope_continuous β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem oldAContactWeight_bound (g:Geometry)(β a:ℝ)(x:XuGap.ActualFiniteSU2OverlapU01.Site g.n)(U:Config g.n):
    ‖oldAContactWeight β a x U‖≤plusBudget a*oldAMassSlopeWeight β U:=by
  unfold oldAContactWeight oldAMassSlopeWeight
  by_cases h:gaugeDensity β U=0
  · simp [h]
  · rw [norm_mul,norm_mul,mul_left_comm (plusBudget a)]
    exact mul_le_mul_of_nonneg_left (actual_A_contact_massless_slope_bound g β a U x h) (norm_nonneg _)

theorem oldPContactWeight_bound (g:Geometry)(β a:ℝ)(x:XuGap.ActualFiniteSU2OverlapU01.Site g.n)(U:Config g.n):
    ‖oldPContactWeight β a x U‖≤plusBudget a*oldPMassSlopeWeight β U:=by
  unfold oldPContactWeight oldPMassSlopeWeight
  by_cases h:Magnetic.gaugeDensity β U=0
  · simp [h]
  · rw [norm_mul,norm_mul,mul_left_comm (plusBudget a)]
    exact mul_le_mul_of_nonneg_left (actual_P_contact_massless_slope_bound g β a U x h) (norm_nonneg _)

theorem oldAContactSlope_integral (g:Geometry)(β a:ℝ)(x:XuGap.ActualFiniteSU2OverlapU01.Site g.n)(S:Set (Config g.n)):
    ‖∫ U in S,oldAContactWeight β a x U ∂linkMeasure g.n‖≤
      plusBudget a*(∫ U in S,oldAMassSlopeWeight β U ∂linkMeasure g.n):=by
  calc
    _≤∫ U in S,‖oldAContactWeight β a x U‖ ∂linkMeasure g.n:=norm_integral_le_integral_norm _
    _≤∫ U in S,plusBudget a*oldAMassSlopeWeight β U ∂linkMeasure g.n:=
      integral_mono ((oldAContactWeight_integrable β a x).restrict.norm)
        ((oldAMassSlopeWeight_integrable β).restrict.const_mul _)
        (oldAContactWeight_bound g β a x)
    _=_:=integral_const_mul _ _

theorem oldPContactSlope_integral (g:Geometry)(β a:ℝ)(x:XuGap.ActualFiniteSU2OverlapU01.Site g.n)(S:Set (Config g.n)):
    ‖∫ U in S,oldPContactWeight β a x U ∂linkMeasure g.n‖≤
      plusBudget a*(∫ U in S,oldPMassSlopeWeight β U ∂linkMeasure g.n):=by
  calc
    _≤∫ U in S,‖oldPContactWeight β a x U‖ ∂linkMeasure g.n:=norm_integral_le_integral_norm _
    _≤∫ U in S,plusBudget a*oldPMassSlopeWeight β U ∂linkMeasure g.n:=
      integral_mono ((oldPContactWeight_integrable β a x).restrict.norm)
        ((oldPMassSlopeWeight_integrable β).restrict.const_mul _)
        (oldPContactWeight_bound g β a x)
    _=_:=integral_const_mul _ _

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldAContactSlope_integral
#print axioms B7ActualOldOriginalObsGauge.oldPContactSlope_integral
