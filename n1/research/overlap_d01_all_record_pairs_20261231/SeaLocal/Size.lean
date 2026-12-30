import SeaLocal.Readouts

/-! A single row controls the full unweighted absolute sum before integration at the comparison mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
open SeaMoment
variable (r : FixedRegulator) (j k : Slot r.geometry.n)
variable {x t y : ℝ} (ht : 0 < t) (hu : t ≤ 1)

include ht hu

theorem finite_size (U : r.gaugeConfig) {R : ℝ} (hr : 0 < R) :
    ∑ c ∈ spectrumRows U, ‖entry r j k t U c‖ ≤
      R/2 * rowEnergy r t j U + 1/(2*R) * density r t U := by
  by_cases e : gaugeDensity r.beta U = 0
  · simp [entry_eq,e,density,rowEnergy]
  have g := gauge_density_nonnegative r.beta U
  have p := (ActualU2ChargeOrientation.actual_pointwise_massive_positive
    r.geometry r.beta U e t ht hu).le
  have a : Active r.beta U t := ⟨e,ht,hu⟩
  have d := mul_le_mul_of_nonneg_left (projected_sum a (unitRow j) (unitRow k) hr)
    (mul_nonneg g p)
  rw [unit_norm,one_pow,mul_one] at d
  apply le_trans _ (d.trans (le_of_eq ?_))
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    rw [entry_eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg g,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ g
    rw [← mul_assoc]
    exact block_transfer a a le_rfl p p _ _ hc
  · rw [rowEnergy,density]
    ring

theorem integral_size {R : ℝ} (hr : 0 < R) {q : Spectator (bare r)} (bq : ∀ z, ‖q z‖ ≤ 1) :
    ‖response r j k t q‖ ≤ R/2 * ledger r t j + 1/(2*R) * SeaZero.volume r t := by
  have a := (row_integrable r ht hu j).const_mul (R/2)
  have b := (integrable_all r t).const_mul (1/(2*R))
  have w : ‖response r j k t q‖ ≤ ∫ U, R/2 * rowEnergy r t j U +
      1/(2*R) * density r t U ∂linkMeasure r.geometry.n := by
    apply norm_integral_le_of_norm_le (a.add b)
    apply Eventually.of_forall
    intro U
    apply le_trans _ (finite_size r j k ht hu U hr)
    unfold read
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro c _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bq (U,c))
  rw [integral_add a b] at w
  simp only [integral_const_mul,divisor_all] at w
  exact w

#print axioms XuGap.SeaLocal.finite_size
#print axioms XuGap.SeaLocal.integral_size

end XuGap.SeaLocal
