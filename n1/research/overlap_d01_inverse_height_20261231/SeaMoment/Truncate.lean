import SeaRatio.Result

/-! Monotone removal of the test cutoff proves integrability as well as the numerical bound. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {v : X → ℝ} (hv : Measurable v) (lo : ∀ z, 0 ≤ v z)

def clipAt (v : X → ℝ) (k : ℕ) (z : X) := min (v z) ((k:ℝ)+1)

include hv in
theorem clip_measurable (k : ℕ) : Measurable (clipAt v k) := hv.min measurable_const

omit [MeasurableSpace X] in
include lo in
theorem clip_nonneg (k : ℕ) (z : X) : 0 ≤ clipAt v k z :=
  le_min (lo _) (by positivity)

omit [MeasurableSpace X] in
theorem clip_monotone (v : X → ℝ) (z : X) : Monotone (fun k => clipAt v k z) :=
  fun _ _ h => min_le_min le_rfl (by exact_mod_cast add_le_add_right h 1)

omit [MeasurableSpace X] in
theorem clip_limit (v : X → ℝ) (z : X) :
    Tendsto (fun k => clipAt v k z) atTop (𝓝 (v z)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (v z)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m] with k hk
  have c : (m:ℝ) ≤ k := by exact_mod_cast hk
  exact (min_eq_left (by linarith : v z ≤ (k:ℝ)+1)).symm

include hv lo in
theorem clip_integral {M : ℝ} (p : 0 ≤ M) (bound : ∀ k, (∫ z, clipAt v k z ∂μ) ≤ M) :
    Integrable v μ ∧ (∫ z, v z ∂μ) ≤ M := by
  have a (k : ℕ) : Integrable (clipAt v k) μ := by
    refine (integrable_const ((k:ℝ)+1)).mono' (clip_measurable hv k).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (clip_nonneg lo k z)]
      exact min_le_right _ _
  have t : Tendsto (fun k => ∫⁻ z, ENNReal.ofReal (clipAt v k z) ∂μ) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal (v z) ∂μ)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun k => (clip_measurable hv k).ennreal_ofReal.aemeasurable
    · exact Eventually.of_forall fun z _ _ h => ENNReal.ofReal_le_ofReal (clip_monotone v z h)
    · exact Eventually.of_forall fun z => (ENNReal.continuous_ofReal.tendsto _).comp (clip_limit v z)
  have e : (∫⁻ z, ENNReal.ofReal (v z) ∂μ) ≤ ENNReal.ofReal M := by
    apply le_of_tendsto t
    exact Eventually.of_forall fun k => by
      rw [← ofReal_integral_eq_lintegral_ofReal (a k) (Eventually.of_forall (clip_nonneg lo k))]
      exact ENNReal.ofReal_le_ofReal (bound k)
  have i : Integrable v μ :=
    ⟨hv.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall lo)).mpr
      (e.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall lo)] at e
  exact ⟨i,(ENNReal.ofReal_le_ofReal_iff p).mp e⟩

#print axioms XuGap.SeaMoment.clipAt
#print axioms XuGap.SeaMoment.clip_measurable
#print axioms XuGap.SeaMoment.clip_nonneg
#print axioms XuGap.SeaMoment.clip_monotone
#print axioms XuGap.SeaMoment.clip_limit
#print axioms XuGap.SeaMoment.clip_integral

end XuGap.SeaMoment
