import SeaHopping.Diagonal

/-! Sum the scalar inequality with the exact squared basis weights and undo the unitary change of coordinates. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem band_sum (C : Op n) (d : Slot n → ℝ) (hd : ∀ j, 1/2 ≤ |d j|)
    (bd : ∀ j, |d j| ≤ 57/8) :
    square (skew C (diagBand d)) ≤
      1/4 * square C + (2/9) * square (skew C (diagBand (d^2))) +
      (57/8) * product (skew C (diagBand d)) (skew C (diagBand (pole ∘ d))) := by
  rw [mass_sum,mass_sum,pair_sum]
  simp only [square,Finset.mul_sum,← Finset.sum_add_distrib,Pi.pow_apply,Function.comp_apply]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  have e := mul_le_mul_of_nonneg_right (band_scalar (hd j) (hd i) (bd j) (bd i))
    (sq_nonneg ‖C i j‖)
  simpa only [add_mul,mul_assoc] using e

theorem spectral_inequality (C V : Op n) (hv : star V * V = 1) (hv' : V * star V = 1)
    (d : Slot n → ℝ) (hd : ∀ j, 1/2 ≤ |d j|) (bd : ∀ j, |d j| ≤ 57/8) :
    square (skew C (spec V d)) ≤
      1/4 * square C + (2/9) * square (skew C ((spec V d)^2)) +
      (57/8) * product (skew C (spec V d)) (skew C (spec V (pole ∘ d))) := by
  have h := band_sum (star V * C * V) d hd bd
  rw [← in_basis C V d hv,← in_basis C V (d^2) hv,← in_basis C V (pole ∘ d) hv,
    square_change _ _ hv',square_change _ _ hv',square_change _ _ hv',
    product_change _ _ _ hv',← spec_pow V hv hv'] at h
  exact h

#print axioms XuGap.SeaHopping.band_sum
#print axioms XuGap.SeaHopping.spectral_inequality

end XuGap.SeaHopping
