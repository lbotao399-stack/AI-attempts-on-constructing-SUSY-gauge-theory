import Mathlib.MeasureTheory.Measure.Sub
import SeaFilter.Result

/-! A finite signed quadrature gives a genuine finite measure when its set readings are nonnegative. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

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
variable {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X]
  (μ : ι → Measure X) (d : ι → ℝ) [∀ i, IsFiniteMeasure (μ i)]
open scoped ENNReal

def part : Measure X := ∑ i, ENNReal.ofReal (d i) • μ i

def recombine : Measure X := part μ d - part μ (-d)

theorem part_finite : IsFiniteMeasure (part μ d) := by
  unfold part
  generalize (Finset.univ : Finset ι) = u
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | @insert a u ha ih =>
      rw [Finset.sum_insert ha]
      haveI : IsFiniteMeasure (ENNReal.ofReal (d a) • μ a) :=
        ⟨by rw [Measure.smul_apply,smul_eq_mul]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
      infer_instance

theorem recombine_finite : IsFiniteMeasure (recombine μ d) := by
  haveI := part_finite μ d
  exact isFiniteMeasure_of_le (part μ d) Measure.sub_le

theorem part_value {v : X → ℂ} (hv : Measurable v) (bv : ∀ x, ‖v x‖ ≤ 1) :
    (∫ x, v x ∂part μ d) = ∑ i, ((max (d i) 0 : ℝ):ℂ) * ∫ x, v x ∂μ i := by
  have h (i : ι) : Integrable v (μ i) :=
    (integrable_const (μ := μ i) (1 : ℝ)).mono' hv.aestronglyMeasurable
      (Filter.Eventually.of_forall bv)
  unfold part
  rw [integral_finset_sum_measure (fun i _ => (h i).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal',Complex.real_smul]

theorem difference_value {v : X → ℂ} (hv : Measurable v) (bv : ∀ x, ‖v x‖ ≤ 1) :
    (∫ x, v x ∂part μ d) - (∫ x, v x ∂part μ (-d)) =
      ∑ i, (d i : ℂ) * ∫ x, v x ∂μ i := by
  rw [part_value μ d hv bv,part_value μ (-d) hv bv,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.neg_apply,← sub_mul,← Complex.ofReal_sub,max_zero_sub_max_neg_zero_eq_self]

#print axioms XuGap.SeaZero.part
#print axioms XuGap.SeaZero.recombine
#print axioms XuGap.SeaZero.part_finite
#print axioms XuGap.SeaZero.recombine_finite
#print axioms XuGap.SeaZero.part_value
#print axioms XuGap.SeaZero.difference_value

end XuGap.SeaZero
