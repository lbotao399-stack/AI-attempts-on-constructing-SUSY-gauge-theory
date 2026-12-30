import SeaZero.Word
import SeaZero.Stages

/-! Interpolation through positive nodes converts integrability at those nodes to continuity of the integral. No quotient enters here. -/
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
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ} {F : ℝ → Ω → ℂ}

omit [MeasurableSpace Ω] in
theorem interpolation_eq (h : ∀ x, DegreeBound d (fun m => F m x)) (m : ℝ) :
    F m = ∑ i : Fin (d+1), fun x => factor d i m * F (grid i.val) x := by
  funext x
  rw [Finset.sum_apply]
  exact reconstruct (h x) m

theorem interpolate_integrable (h : ∀ x, DegreeBound d (fun m => F m x))
    (hi : ∀ j : ℕ, Integrable (F (grid j)) μ) (m : ℝ) : Integrable (F m) μ := by
  rw [interpolation_eq h m]
  convert integrable_finset_sum (Finset.univ : Finset (Fin (d+1)))
    (fun i _ => (hi i.val).const_mul (factor d i m)) using 1
  funext x
  rw [Finset.sum_apply]

theorem interpolate_integral (h : ∀ x, DegreeBound d (fun m => F m x))
    (hi : ∀ j : ℕ, Integrable (F (grid j)) μ) (m : ℝ) :
    (∫ x, F m x ∂μ) = ∑ i : Fin (d+1),
      factor d i m * ∫ x, F (grid i.val) x ∂μ := by
  rw [interpolation_eq h m]
  simp only [Finset.sum_apply]
  rw [integral_finset_sum _ (fun i _ => (hi i.val).const_mul (factor d i m))]
  simp_rw [integral_const_mul]

theorem interpolate_continuous (h : ∀ x, DegreeBound d (fun m => F m x))
    (hi : ∀ j : ℕ, Integrable (F (grid j)) μ) :
    Continuous (fun m => ∫ x, F m x ∂μ) := by
  rw [show (fun m => ∫ x, F m x ∂μ) = _ from funext (interpolate_integral h hi)]
  exact continuous_finset_sum _ (fun i _ => (weight_cont d i).mul continuous_const)

#print axioms XuGap.SeaZero.interpolation_eq
#print axioms XuGap.SeaZero.interpolate_integrable
#print axioms XuGap.SeaZero.interpolate_integral
#print axioms XuGap.SeaZero.interpolate_continuous

end XuGap.SeaZero
