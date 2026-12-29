import VisibleModes.VisibleCap

/-! An estimate on one measurable event. The observer is not used
to define it. Absolute control of the grouped remainder suffices.
For the probability estimate even signed control suffices. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F G : Ω → ℂ)

theorem visible_mass (iF : Integrable F μ) (iG : Integrable G μ)
    {S : Set Ω} (hs : MeasurableSet S)
    (h : ∀ ω, G ω ≠ 0 → ω ∈ S) :
    ‖∫ ω, F ω ∂μ‖ - (∫ ω, ‖F ω - G ω‖ ∂μ) ≤ ∫ ω in S, ‖F ω‖ ∂μ := by
  have p : ∀ ω, ‖F ω‖ ≤ S.indicator (fun w => ‖F w‖) ω + ‖F ω - G ω‖ := by
    intro ω
    by_cases hm : ω ∈ S
    · rw [Set.indicator_of_mem hm]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · have z := not_not.mp (mt (h ω) hm)
      rw [Set.indicator_of_not_mem hm,z,sub_zero,zero_add]
  have e := integral_mono_ae iF.norm
    ((iF.norm.indicator hs).add (iF.sub iG).norm) (Eventually.of_forall p)
  simp only [Pi.add_apply] at e
  rw [integral_add (iF.norm.indicator hs) (iF.sub iG).norm,integral_indicator hs] at e
  exact sub_le_iff_le_add.mpr ((norm_integral_le_integral_norm F).trans e)

theorem visible_probability [IsFiniteMeasure μ] (iG : Integrable G μ)
    {S : Set Ω} (hs : MeasurableSet S)
    (h : ∀ ω, G ω ≠ 0 → ω ∈ S) {C : ℝ} (cap : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ C) :
    ‖∫ ω, G ω ∂μ‖ ≤ μ.real S * C := by
  have b : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ S.indicator (fun _ => C) ω := by
    filter_upwards [cap] with ω hw
    by_cases t : ω ∈ S
    · rw [Set.indicator_of_mem t]; exact hw
    · have z := not_not.mp (mt (h ω) t)
      rw [Set.indicator_of_not_mem t,z,norm_zero]
  have e := integral_mono_ae iG.norm ((integrable_const C).indicator hs) b
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul] at e
  exact (norm_integral_le_integral_norm G).trans e

theorem visible_signed (iF : Integrable F μ) (iG : Integrable G μ) :
    ‖∫ ω, F ω ∂μ‖ - ‖∫ ω, (F ω - G ω) ∂μ‖ ≤ ‖∫ ω, G ω ∂μ‖ := by
  rw [integral_sub iF iG,sub_le_comm]
  exact norm_sub_norm_le _ _

#print axioms XuGap.visible_mass
#print axioms XuGap.visible_probability
#print axioms XuGap.visible_signed
end XuGap
