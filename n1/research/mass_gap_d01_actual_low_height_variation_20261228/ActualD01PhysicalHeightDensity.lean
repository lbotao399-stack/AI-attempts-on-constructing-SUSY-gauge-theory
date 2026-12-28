import XuGap.ActualD01OriginalHeightBound
import XuGap.ActualU2VacuumLaw
namespace XuGap.ActualD01PhysicalHeightDensity
noncomputable section
open scoped Matrix
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01NativeInverse ActualD01SpectralProjection
open ActualD01PhysicalRowNorm ActualD01OriginalTwoSource ActualD01SingularOpposite ActualD01OriginalHeightBound
open XuGap.OriginalMeasure ActualU2VacuumLaw
variable (r:ActualU1FiniteRegulator)
/-- Exact original request with the actual native height spectral projection on the first physical row. All physical powers and gauge dependence are kept in f,g. -/
def heightRequest (c:ℝ) (f g:r.gaugeConfig → r.slots → ℂ):ActualU1FiniteSourceRequest r :=
  ⟨2,fun U=>![f U ᵥ* heightProjection U c,g U]⟩
def heightDensity (c:ℝ) (f g:r.gaugeConfig → r.slots → ℂ) (U:r.gaugeConfig):ℂ:=
  (gaugeDensity r.beta U:ℂ)*fieldWord U masslessTuning 2 ((heightRequest r c f g).rows U)/
      actualU1VacuumDenominator r
theorem height_source_original (c:ℝ) (f g:r.gaugeConfig → r.slots → ℂ):
    actualU1SourceFunctional r (heightRequest r c f g)=
      ∫ U,heightDensity r c f g U ∂linkMeasure r.geometry.n := by
  unfold actualU1SourceFunctional actualU1SourceNumerator FixedRegulator.originalNumerator numerator heightDensity
  rw [integral_div]
  rfl
theorem original_vacuum_density_weight (U:r.gaugeConfig):
    originalVacuumDensity r U=weight r U/partition r := by
  unfold originalVacuumDensity
  rw [←weight_cast r U,actual_partition]
  simp
theorem actual_height_density_bound (c:ℝ) (hc:0≤c) (hc1:c≤1)
    (f g:r.gaugeConfig → r.slots → ℂ)
    (hf:∀ U,f U ᵥ* chir=f U) (hg:∀ U,g U ᵥ* chir= -g U) (U:r.gaugeConfig):
    ‖heightDensity r c f g U‖≤
      originalVacuumDensity r U*c*physicalInverseRowNorm U c (f U)*physicalInverseRowNorm U c (g U) := by
  by_cases ha:gaugeDensity r.beta U=0
  · simp [heightDensity,ha,originalVacuumDensity]
  by_cases hd:IsUnit (overlap U)
  · have hb:=actual_regular_height_two_bound r.beta U ha hd c hc hc1 (f U) (g U) (hf U) (hg U)
    have hv:‖vacuum U masslessTuning‖=(vacuum U masslessTuning).re:=by
      -- direct real equality from the original ordered vacuum sign
      have hr:(vacuum U masslessTuning)=((vacuum U masslessTuning).re:ℂ):=
        (Complex.conj_eq_iff_re.mp (vacuum_real r.beta U _ r.geometry.even ha)).symm
      calc
        _=‖((vacuum U masslessTuning).re:ℂ)‖:=congrArg norm hr
        _=_:=by
          rw [Complex.norm_real,Real.norm_eq_abs]
          exact abs_of_nonneg (vacuum_nonnegative r.beta U r.geometry.even ha _ le_rfl)
    have hw:gaugeDensity r.beta U≥0:=density_nonneg _ _
    have hp:0<partition r:=partition_pos r
    unfold heightDensity
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,actual_partition,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,original_vacuum_density_weight]
    change (gaugeDensity r.beta U*‖fieldWord U masslessTuning 2 ![f U ᵥ*heightProjection U c,g U]‖)/partition r≤_
    rw [hv] at hb
    calc
      _≤gaugeDensity r.beta U*((vacuum U masslessTuning).re*c*
        physicalInverseRowNorm U c (f U)*physicalInverseRowNorm U c (g U))/partition r:=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hw) hp.le
      _=_:=by unfold weight; ring
  · have hunit:¬IsUnit (r.actualD U):=by simpa [fixed_massless_literal] using hd
    have hz:=singular_opposite_original_word_zero r U ha hunit (f U ᵥ* heightProjection U c) (g U)
      (height_chiral_plus r.beta U ha c (f U) (hf U)) (hg U)
    unfold heightDensity
    change ‖(gaugeDensity r.beta U:ℂ)*fieldWord U masslessTuning 2 ![f U ᵥ*heightProjection U c,g U]/actualU1VacuumDenominator r‖≤_
    rw [hz,mul_zero,zero_div,norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (originalVacuumDensity_nonneg r U) hc) (norm_nonneg _)) (norm_nonneg _)
#print axioms height_source_original
#print axioms original_vacuum_density_weight
#print axioms actual_height_density_bound
end
end XuGap.ActualD01PhysicalHeightDensity
