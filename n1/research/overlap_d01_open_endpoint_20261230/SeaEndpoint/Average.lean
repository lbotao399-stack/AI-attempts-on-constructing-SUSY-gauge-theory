import SeaFloor.Result
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! A single raw rotation integrated on the same product of Haar measures. The density may be signed and need only be integrable. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
variable {n : ℕ} [NeZero n] {x y : Site n} (p : Walk x y)

theorem joint_integrable {D : Config n → ℂ} (hD : Integrable D (linkMeasure n))
    {φ : SU2 → ℂ} (hφ : Measurable φ) {K : ℝ} (hk : ∀ u, ‖φ u‖ ≤ K) :
    Integrable (fun z : SU2 × Config n => φ (readPath z.2 p * z.1) * D z.2)
      (gaugeHaar.prod (linkMeasure n)) := by
  have hi : Integrable (fun z : SU2 × Config n => K * ‖D z.2‖)
      (gaugeHaar.prod (linkMeasure n)) :=
    (integrable_const K).mul_prod hD.norm
  have h : Measurable (fun z : SU2 × Config n => φ (readPath z.2 p * z.1)) :=
    hφ.comp (((read_cont p).measurable.comp measurable_snd).mul measurable_fst)
  exact hi.mono' (h.aestronglyMeasurable.mul hD.aestronglyMeasurable.snd)
    (Filter.Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hk _) (norm_nonneg _))

theorem weighted_haar (hne : x ≠ y) {D : Config n → ℂ} (hD : Integrable D (linkMeasure n))
    (fixed : ∀ u U, D (gauge (endChange y u) U) = D U)
    {φ : SU2 → ℂ} (hφ : Measurable φ) {K : ℝ} (hk : ∀ u, ‖φ u‖ ≤ K) :
    (∫ U, φ (readPath U p) * D U ∂linkMeasure n) =
      (∫ u, φ u ∂gaugeHaar) * ∫ U, D U ∂linkMeasure n := by
  have step (u : SU2) :
      (∫ U, φ (readPath U p * u) * D U ∂linkMeasure n) =
        ∫ U, φ (readPath U p) * D U ∂linkMeasure n := by
    conv_rhs => rw [← gauge_integral (endChange y u) (fun U => φ (readPath U p) * D U)]
    simp only [right_change p hne, fixed]
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have e := integral_integral_swap (μ:=gaugeHaar) (ν:=linkMeasure n)
    (f:=fun u U => φ (readPath U p * u) * D U) (joint_integrable p hD hφ hk)
  simp_rw [step] at e
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at e
  rw [e,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  rw [integral_mul_const,integral_mul_left_eq_self φ (readPath U p)]

#print axioms XuGap.SeaEndpoint.joint_integrable
#print axioms XuGap.SeaEndpoint.weighted_haar

end XuGap.SeaEndpoint
