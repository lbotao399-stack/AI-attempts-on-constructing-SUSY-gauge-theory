import Su2Construction.Normalization
import SeaRoots.Law

/-! Transport every row by the very frame acting on the Majorana kernel.
The argument also applies at a zero of its Pfaffian. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open SeaRoots

variable (r : FixedRegulator) (m : ℝ) (g : Frames r.geometry.n) {k : ℕ}

theorem gauge_word (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0)
    (f : Fin k → r.slots → ℂ) :
    fieldWord (SeaRoots.gauge g U) m k (fun j => f j ᵥ* star (frame g)) =
      fieldWord U m k f := by
  have h := source_congruence (majoranaMatrix U m) (star (frame g))
    (skew_majorana r.beta U m ha) f
  rw [frame_transpose, ← order_det, ordered_orientation r.geometry, mul_one] at h
  change orderedWord _ _ (orderedMatrix (turn g (majoranaMatrix U m))) _ = _ at h
  rw [turn_majorana] at h
  exact h

theorem gauge_density (U : r.gaugeConfig) (f : Fin k → r.slots → ℂ) :
    (gaugeDensity r.beta (SeaRoots.gauge g U) : ℂ) *
      fieldWord (SeaRoots.gauge g U) m k (fun j => f j ᵥ* star (frame g)) =
    (gaugeDensity r.beta U : ℂ) * fieldWord U m k f := by
  rw [invariant_density]
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [ha]
  · rw [gauge_word r m g U ha]

theorem gauge_expectation (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    expectation r.beta m k (fun U j =>
        f (SeaRoots.gauge g⁻¹ U) j ᵥ* star (frame g)) =
      expectation r.beta m k f := by
  unfold expectation numerator
  apply congrArg (· / denominator (n := r.geometry.n) r.beta m)
  rw [← gauge_integral g]
  apply integral_congr_ae
  filter_upwards with U
  simp only [gauge_undo]
  exact gauge_density r m g U (f U)

theorem gauge_tested (f F : r.gaugeConfig → Fin k → r.slots → ℂ)
    (c C : r.gaugeConfig → ℂ)
    (hf : ∀ U, gaugeDensity r.beta U ≠ 0 →
      F (SeaRoots.gauge g U) = fun j => f U j ᵥ* star (frame g))
    (hc : ∀ U, gaugeDensity r.beta U ≠ 0 → C (SeaRoots.gauge g U) = c U) :
    (∫ U, C U * ((gaugeDensity r.beta U : ℂ) * fieldWord U m k (F U))
        ∂linkMeasure r.geometry.n) =
    ∫ U, c U * ((gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U))
        ∂linkMeasure r.geometry.n := by
  rw [← gauge_integral g]
  apply integral_congr_ae
  filter_upwards with U
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [invariant_density,ha]
  rw [hc U ha,hf U ha,gauge_density]

theorem gauge_field (f : r.slots → ℂ) :
    r.physicalFieldRow (f ᵥ* star (frame g)) =
      r.physicalFieldRow f ᵥ* star (frame g) := by
  rw [smeared_vector,smeared_vector,Matrix.vecMul_smul]

theorem equation_dual (U : r.gaugeConfig) (f : r.slots → ℂ) :
    eqDual r f ᵥ* majoranaMatrix U m = equationRow r.spacing m U f := by
  rw [eqDual,Matrix.vecMul_smul,Matrix.vecMul_vecMul,majoranaMatrix,
    ← mul_assoc,charge_inverse,one_mul]
  rfl

theorem gauge_equation (U : r.gaugeConfig) (f : r.slots → ℂ) :
    equationRow r.spacing m (SeaRoots.gauge g U) (f ᵥ* star (frame g)) =
      equationRow r.spacing m U f ᵥ* star (frame g) := by
  have h : star (frame g) * massive (SeaRoots.gauge g U) m =
      massive U m * star (frame g) := by
    rw [← turn_massive]
    change star (frame g) * (frame g * massive U m * star (frame g)) = _
    rw [← mul_assoc, ← mul_assoc, cancel_left, one_mul]
  change ((r.spacing * Real.sqrt r.spacing : ℝ) : ℂ) •
      ((f ᵥ* star (frame g)) ᵥ* massive (SeaRoots.gauge g U) m) =
    (((r.spacing * Real.sqrt r.spacing : ℝ) : ℂ) • (f ᵥ* massive U m)) ᵥ* star (frame g)
  rw [Matrix.vecMul_smul,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,h]

end XuGap.Su2Construction
end
