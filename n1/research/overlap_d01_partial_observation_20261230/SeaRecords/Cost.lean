import SeaRecords.Projection

/-! The best unit prediction has twice the loss. The least square error lies between the loss and twice the loss. -/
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

def lossOf (μ : @Measure X m₀) (m : MeasurableSpace X) (z : X → ℂ) :=
  μ.real Set.univ - visible μ m z

theorem predictor_error [IsFiniteMeasure μ] (hm : m ≤ m₀) (hz : Integrable z μ)
    (hu : ∀ x, ‖z x‖ = 1) :
    error μ z (fun x => conj (choosePhase μ m z x)) = 2 * lossOf μ m z := by
  have ha := (phase_meas μ m z).mono hm le_rfl
  have hn : ∀ x, ‖conj (choosePhase μ m z x)‖ = 1 := by
    intro x
    rw [RCLike.norm_conj,phase_unit]
  have hb := Filter.Eventually.of_forall (f := ae μ) fun x => (hn x).le
  have hi : Integrable (fun x => conj (choosePhase μ m z x)) μ :=
    (integrable_const (1:ℝ)).mono' (Complex.continuous_conj.measurable.comp ha).aestronglyMeasurable hb
  rw [error_formula hz (Filter.Eventually.of_forall fun x => (hu x).le) hi hb]
  simp only [hu,hn,one_pow,integral_const,smul_eq_mul,mul_one,starRingEnd_self_apply,lossOf]
  rw [attain hm hz,Complex.ofReal_re]
  ring

theorem variance_bounds [IsFiniteMeasure μ] (hm : m ≤ m₀) (hz : Integrable z μ)
    (hu : ∀ x, ‖z x‖ = 1) :
    lossOf μ m z ≤ error μ z (mean μ m z) ∧ error μ z (mean μ m z) ≤ 2 * lossOf μ m z := by
  have hd := mean_disk hm hz hu
  constructor
  · rw [variance hm hz hu, lossOf]
    apply sub_le_sub_left
    refine integral_mono_ae (square_int (mean_int μ m z) hd) (mean_int μ m z).norm ?_
    filter_upwards [hd] with x hx
    exact by simpa [pow_two] using mul_le_mul_of_nonneg_left hx (norm_nonneg (mean μ m z x))
  · rw [← predictor_error hm hz hu]
    refine least_square hm hz hu
      (Complex.continuous_conj.measurable.comp (phase_meas μ m z)) ?_
    exact Filter.Eventually.of_forall fun x => by simp [phase_unit]

theorem chain_gain [IsFiniteMeasure μ] {l : MeasurableSpace X}
    (hm : l ≤ m₀) (hl : m ≤ l) (hz : Integrable z μ) (hu : ∀ x, ‖z x‖ = 1) :
    error μ z (mean μ m z) =
      error μ z (mean μ l z) + error μ (mean μ l z) (mean μ m z) := by
  rw [project hm hz hu ((mean_meas μ m z).mono hl le_rfl)
    (mean_disk (hl.trans hm) hz hu),variance hm hz hu]

#print axioms XuGap.SeaRecords.lossOf
#print axioms XuGap.SeaRecords.predictor_error
#print axioms XuGap.SeaRecords.variance_bounds
#print axioms XuGap.SeaRecords.chain_gain

end XuGap.SeaRecords
