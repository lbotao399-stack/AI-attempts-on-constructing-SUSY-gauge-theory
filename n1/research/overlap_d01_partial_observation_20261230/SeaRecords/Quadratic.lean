import SeaRecords.Ball

/-! Quadratic error sees the conditional mean. All norms use the unaltered finite positive measure. -/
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

def error (μ : @Measure X m₀) (z q : X → ℂ) : ℝ := ∫ x, ‖z x - q x‖ ^ 2 ∂μ

theorem square_int [IsFiniteMeasure μ] (hz : Integrable z μ)
    (hb : ∀ᵐ x ∂μ, ‖z x‖ ≤ 1) : Integrable (fun x => ‖z x‖ ^ 2) μ := by
  refine (integrable_const (1:ℝ)).mono' (hz.1.norm.pow 2) ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans (by norm_num)

theorem cross_int (hz : Integrable z μ) (hq : Integrable q μ)
    (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1) :
    Integrable (fun x => (conj (q x)*z x).re) μ := by
  have ha : AEStronglyMeasurable (fun x => conj (q x)) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable hq.1
  have h : ∀ᵐ x ∂μ, ‖conj (q x)‖ ≤ 1 := by simpa using hb
  exact (hz.bdd_mul' ha h).re

theorem error_formula [IsFiniteMeasure μ] (hz : Integrable z μ)
    (hu : ∀ᵐ x ∂μ, ‖z x‖ ≤ 1) (hq : Integrable q μ) (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1) :
    error μ z q =
      (∫ x, ‖z x‖ ^ 2 ∂μ) + (∫ x, ‖q x‖ ^ 2 ∂μ) - 2 * (∫ x, conj (q x) * z x ∂μ).re := by
  have ha : AEStronglyMeasurable (fun x => conj (q x)) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable hq.1
  have h : ∀ᵐ x ∂μ, ‖conj (q x)‖ ≤ 1 := by simpa using hb
  have e : ∫ x, (conj (q x) * z x).re ∂μ = (∫ x, conj (q x) * z x ∂μ).re :=
    integral_re (hz.bdd_mul' ha h)
  have i := square_int hz hu
  have j := square_int hq hb
  have ij : Integrable (fun x => ‖z x‖ ^ 2 + ‖q x‖ ^ 2) μ := i.add j
  rw [← e,← integral_add i j,← integral_const_mul,← integral_sub ij
    ((cross_int hz hq hb).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, mul_comm (z x)]

#print axioms XuGap.SeaRecords.error
#print axioms XuGap.SeaRecords.square_int
#print axioms XuGap.SeaRecords.cross_int
#print axioms XuGap.SeaRecords.error_formula

end XuGap.SeaRecords
