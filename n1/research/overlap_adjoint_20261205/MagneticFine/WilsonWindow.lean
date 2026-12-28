import WilsonHaar

/-!
# Counting the displacement window before summing the Wilson series
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

open Finset UnitAddTorus MeasureTheory Filter Topology
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaCLM)
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeSmoothBandAlias947
open XuGap.NativeSmoothBandAliasSum947 (boxProduct)
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.NativeOverlapGradientSymbol947 XuGap.NativeActualSmoothBand947
open XuGap.ActualNativeTorusLift (Torus circleMap)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandHaar (basisSpin haarEntry haarEntry_real)
open XuGap.ActualNativeBandKernel (KOp KOp_basis_entry)
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open XuGap.ActualU1SignScalarU01
variable {p : Fin 4 → ℝ}
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusLift (circleRep circleRep_right)
open XuGap.ActualNativeCenteredReduction (centerReal centerIndex centered_abs)
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem kernel_split (z : Index) : KOp 0 z =
    (1/2:ℂ) • ((if z=0 then 1 else 0) + (1/16:ℂ) • mFourierCoeff normSeries z) := by
  let g : Torus → SpinMap := fun x => (1/16:ℂ) • normSeries x
  have c : Continuous g := continuous_const.smul normSeries_cont
  rw [←kernel_exact,show fourierOverlap = fun x => (1/2:ℂ) • (((fun _ : Torus => (1:SpinMap)) + g) x) from rfl,
    spin_coeff_smul,spin_coeff_add z continuous_const c,spin_coeff_unit]
  unfold g
  rw [spin_coeff_smul]

def windowCost (r : ℕ) : ℝ := (2*(r:ℝ)+1)^4 * (1+(r:ℝ))^2

theorem window_pos (r : ℕ) : 0 < windowCost r := by unfold windowCost; positivity

variable {F : Torus → SpinMap} {r : ℕ} {B : ℝ}
    (a : withinRadius F r) (h : ∀ x, ‖F x‖ ≤ B)

include a in
theorem window_finite : Summable (fun z => (1+indexLength z)^2*‖mFourierCoeff F z‖) :=
  summable_of_ne_finset_zero (s:=freqCube r) fun z e => by rw [freq_zero a z e,norm_zero,mul_zero]

include a h in
theorem window_estimate :
    (∑' z, (1+indexLength z)^2*‖mFourierCoeff F z‖) ≤ windowCost r * B := by
  rw [tsum_eq_sum (s:=freqCube r) (fun z e => by rw [freq_zero a z e,norm_zero,mul_zero])]
  have bp := (norm_nonneg _).trans (h 0)
  refine (sum_le_card_nsmul _ _ ((1+(r:ℝ))^2*B) ?_).trans ?_
  · intro z _
    by_cases g : indexLength z ≤ r
    · have := index_nonneg z
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) _) (spin_coeff_bound z h)
        (norm_nonneg _) (sq_nonneg _)
    rw [a z (lt_of_not_ge g),norm_zero,mul_zero]
    positivity
  rw [cube_card,nsmul_eq_mul,windowCost]
  push_cast
  exact (mul_assoc _ _ _).symm.le

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.kernel_split
#print axioms XuGap.MagneticGrid.window_pos
#print axioms XuGap.MagneticGrid.window_finite
#print axioms XuGap.MagneticGrid.window_estimate
