import SeaRecords.Quadratic

/-! Orthogonal projection on the recorded variables, with only almost sure bounds on the competitor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : @Measure X m₀}
variable {q z : X → ℂ}

theorem cross_mean [IsFiniteMeasure μ] (hm : m ≤ m₀) (hz : Integrable z μ)
    (hq : Measurable[m] q) (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1) :
    (∫ x, conj (q x) * z x ∂μ) = ∫ x, conj (q x) * mean μ m z x ∂μ := by
  let D := {x | ‖q x‖ ≤ 1}
  let r := D.indicator (fun x => conj (q x))
  have hD : MeasurableSet[m] D := hq (isClosed_le continuous_norm continuous_const).measurableSet
  have hr : Measurable[m] r := (Complex.continuous_conj.measurable.comp hq).indicator hD
  have h : ∀ x, ‖r x‖ ≤ 1 := by
    intro x
    by_cases he : x ∈ D
    · rw [show r x = conj (q x) from Set.indicator_of_mem he _, RCLike.norm_conj]
      exact he
    · simp [r,he]
  have e (g : X → ℂ) : (∫ x, conj (q x) * g x ∂μ) = ∫ x, r x * g x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hb] with x hx
    exact congrArg (fun t => t * g x) (Set.indicator_of_mem (show x ∈ D from hx) (fun y => conj (q y))).symm
  rw [e z,e (mean μ m z),mean_pairing hm hr h hz]

theorem project [IsFiniteMeasure μ] (hm : m ≤ m₀) (hz : Integrable z μ)
    (hu : ∀ x, ‖z x‖ = 1) (hq : Measurable[m] q) (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1) :
    error μ z q =
      μ.real Set.univ - (∫ x, ‖mean μ m z x‖ ^ 2 ∂μ) + error μ (mean μ m z) q := by
  have i : Integrable q μ :=
    (integrable_const (1:ℝ)).mono' (hq.mono hm le_rfl).aestronglyMeasurable hb
  rw [error_formula hz (Filter.Eventually.of_forall fun x => (hu x).le) i hb,
    error_formula (mean_int μ m z) (mean_disk hm hz hu) i hb, cross_mean hm hz hq hb]
  simp only [hu,one_pow,integral_const,smul_eq_mul,mul_one]
  ring

theorem variance [IsFiniteMeasure μ] (hm : m ≤ m₀) (hz : Integrable z μ)
    (hu : ∀ x, ‖z x‖ = 1) :
    error μ z (mean μ m z) = μ.real Set.univ - ∫ x, ‖mean μ m z x‖ ^ 2 ∂μ := by
  rw [project hm hz hu (mean_meas μ m z) (mean_disk hm hz hu)]
  simp [error]

theorem least_square [IsFiniteMeasure μ] (hm : m ≤ m₀) (hz : Integrable z μ)
    (hu : ∀ x, ‖z x‖ = 1) (hq : Measurable[m] q) (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1) :
    error μ z (mean μ m z) ≤ error μ z q := by
  rw [project hm hz hu hq hb,variance hm hz hu]
  exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))

#print axioms XuGap.SeaRecords.cross_mean
#print axioms XuGap.SeaRecords.project
#print axioms XuGap.SeaRecords.variance
#print axioms XuGap.SeaRecords.least_square

end XuGap.SeaRecords
