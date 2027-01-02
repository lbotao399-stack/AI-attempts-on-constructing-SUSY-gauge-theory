import Su2Quartic.Partition

/-! Normalized complex readings for the actual conditional Haar integral, including the null-fiber boundary. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


open ActualU1GaugeContinuityU01 ActualU2GaugeMass
variable [NeZero n] {β m : ℝ} {V : Config n}

/-- Conditional law of the degree-zero coarse coefficient. On a null
fiber the quotient is zero and is never used to recover an unweighted expectation. -/
def expectation (β m : ℝ) (V : Config n) (f : Config (n*3) → ℂ) : ℂ :=
  integrateFiber (fun U => (density β m U:ℂ) * f U) V / (partition β m V:ℂ)

theorem expect_const (hp : 0 < partition β m V) (c : ℂ) :
    expectation β m V (fun _ => c) = c := by
  have hz : (partition β m V:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold expectation integrateFiber
  rw [integral_mul_const,integral_complex_ofReal]
  exact mul_div_cancel_left₀ c hz

variable {f g : Config (n*3) → ℂ}

theorem expect_add (hf : Block.Bounded (n*3) f) (hg : Block.Bounded (n*3) g) :
    expectation β m V (fun U => f U + g U) = expectation β m V f + expectation β m V g := by
  unfold expectation integrateFiber
  simp only [mul_add]
  rw [integral_add (((density_bounded n β m).mul hf).slice V)
    (((density_bounded n β m).mul hg).slice V),add_div]

theorem expect_sub (hf : Block.Bounded (n*3) f) (hg : Block.Bounded (n*3) g) :
    expectation β m V (fun U => f U - g U) = expectation β m V f - expectation β m V g := by
  unfold expectation integrateFiber
  simp only [mul_sub]
  rw [MeasureTheory.integral_sub (((density_bounded n β m).mul hf).slice V)
    (((density_bounded n β m).mul hg).slice V),sub_div]

theorem expect_mul (c : ℂ) (f : Config (n*3) → ℂ) :
    expectation β m V (fun U => f U * c) = expectation β m V f * c := by
  unfold expectation integrateFiber
  simp only [← mul_assoc]
  rw [integral_mul_const,div_mul_eq_mul_div]

theorem expect_neg (f : Config (n*3) → ℂ) :
    expectation β m V (fun U => -f U) = -expectation β m V f := by
  unfold expectation integrateFiber
  simp only [mul_neg,integral_neg,neg_div]

theorem expect_norm (e : Even n) (hm : 0 ≤ m) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ U, gaugeDensity β U ≠ 0 → ‖f U‖ ≤ C) :
    ‖expectation β m V f‖ ≤ C := by
  have hp := partition_nonneg e hm β V
  rcases hp.eq_or_lt with h0|hp
  · simpa [expectation,← h0] using hc
  unfold expectation
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp,mul_comm C]
  unfold partition integrateFiber
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((fiber_integrable (density_continuous n β m) V).mul_const C)
  refine Eventually.of_forall fun w => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonneg e hm β _)]
  by_cases hw : gaugeDensity β (rebuild V w) = 0
  · simp [density,hw]
  exact mul_le_mul_of_nonneg_left (h _ hw) (density_nonneg e hm β _)

end XuGap.Su2Construction.Quartic
end
