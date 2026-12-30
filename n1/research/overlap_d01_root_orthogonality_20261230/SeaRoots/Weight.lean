import SeaRoots.Control

/-! The weighted complex integrand is continuous even across a vanishing gauge density. The inverse is never estimated on the excluded side of the cutoff. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)


def weight (s : ActualU1ResidualStage) (f w : Family s) (U : Field s) : ℂ :=
  sea s U * pairing (center U s.mass) (f U) (w U)

include hs in
theorem weight_cont {f w : Family s} (hf : Continuous f) (hw : Continuous w) :
    Continuous (weight s f w) := by
  apply continuous_iff_continuousAt.mpr
  intro U
  by_cases hu : sea s U = 0
  · let cap (V : Field s) := sea s V * (‖col (f V)‖ * ‖col (w V)‖ / s.mass)
    have hh : Continuous cap := (sea_continuous s).mul
      (((col_continuous.comp hf).norm.mul (col_continuous.comp hw).norm).div_const _)
    have ht : Tendsto cap (𝓝 U) (𝓝 0) := by
      have he : cap U = 0 := by simp [cap,hu]
      rw [← he]
      exact hh.continuousAt
    unfold ContinuousAt
    have he : weight s f w U = 0 := by simp [weight,hu]
    rw [he]
    apply squeeze_zero_norm (a := cap) _ ht
    intro V
    rw [weight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sea_nonneg s hs V)]
    by_cases hv : sea s V = 0
    · simp [hv,cap]
    exact mul_le_mul_of_nonneg_left (pair_bound (sea_active s hs hv) _ _) (sea_nonneg s hs V)
  exact ((sea_continuous s).continuousAt.ofReal).mul
    (pair_at (sea_active s hs hu) hf.continuousAt hw.continuousAt)

include hs in
theorem weight_ok {f w : Family s} (hf : Continuous f) (hw : Continuous w) :
    Integrable (weight s f w) (links s) := by
  letI : IsProbabilityMeasure (links s) := by unfold links linkMeasure; infer_instance
  exact (weight_cont hs hf hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

#print axioms XuGap.SeaRoots.weight
#print axioms XuGap.SeaRoots.weight_cont
#print axioms XuGap.SeaRoots.weight_ok

end XuGap.SeaRoots
