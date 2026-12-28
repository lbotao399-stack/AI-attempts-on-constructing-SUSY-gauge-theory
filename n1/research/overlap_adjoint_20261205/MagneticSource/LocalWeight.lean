import LocalOffset

/-!
# Exact separation of the central error and the radial inverse weight
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite axisBlocks)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeInverseSum (liftFreq radius)
open XuGap.MagneticSpin947 (Spin)
variable {n : ℕ} [NeZero n] {A : Config n} {δ D : ℝ}
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_comparison liftFreq_radius_pos invRadius invRadius_nonneg)
variable {M R : ℝ}

def divideRadial (n : ℕ) [NeZero n] : FlatGrid n →ₗ[ℂ] FlatGrid n where
  toFun v := asSite.symm fun y => (freqEnergy y:ℂ)⁻¹ • v y
  map_add' u v := by
    apply PiLp.ext
    intro y
    exact smul_add (freqEnergy y:ℂ)⁻¹ (u y) (v y)
  map_smul' c v := by
    apply PiLp.ext
    intro y
    exact smul_comm (freqEnergy y:ℂ)⁻¹ c (v y)

theorem divide_apply (v : FlatGrid n) (y : FlatSite n) :
    divideRadial n v y = (freqEnergy y:ℂ)⁻¹ • v y := rfl

theorem energy_center (n : ℕ) [NeZero n] : freqEnergy (0:FlatSite n) = 0 := by
  simp [freqEnergy,NativeOverlapGradientSymbol947.wilsonT,NativeOverlapGradientSymbol947.wilsonZ,
    NativeSmoothBandGradient947.centeredMomentum]

theorem radial_remainder (v : FlatGrid n) :
    ‖v-radialTerm (divideRadial n v)‖ = ‖v 0‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,sum_eq_single (0:FlatSite n)]
  · rw [PiLp.sub_apply,radial_value,energy_center,Complex.ofReal_zero,zero_smul,sub_zero]
  · intro y _ hy
    have h : 0 < freqEnergy y := ActualNativeInverseSum.freq_positive y hy
    rw [PiLp.sub_apply,radial_value,divide_apply,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr h.ne'),
      sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  · simp

theorem radius_divide (y : FlatSite n) :
    (freqEnergy y)⁻¹ * ((n:ℝ)⁻¹^2*(1+siteRadius y)) ≤ (siteRadius y)⁻¹ := by
  by_cases e : y = 0
  · simp [e,energy_center,siteRadius_zero]
  have a : 1 ≤ siteRadius y := by unfold siteRadius; exact_mod_cast liftFreq_radius_pos y e
  have b : 0 < freqEnergy y := ActualNativeInverseSum.freq_positive y e
  have p : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have c : 0 < siteRadius y := zero_lt_one.trans_le a
  rw [inv_mul_le_iff₀ b,inv_pow,inv_mul_le_iff₀ (pow_pos p _),←mul_assoc,
    ←div_eq_mul_inv,le_div_iff₀ c]
  have f : 16*siteRadius y^2 ≤ (n:ℝ)^2*freqEnergy y := freq_comparison y
  nlinarith only [a,f]

theorem divide_bound (y : FlatSite n) (v : FlatGrid n) {K w : ℝ} (p : 0 ≤ K) (a : 0 ≤ w)
    (h : ‖v y‖ ≤ K*(n:ℝ)⁻¹^2*(1+siteRadius y)*w) :
    ‖divideRadial n v y‖ ≤ K*(siteRadius y)⁻¹*w := by
  rw [divide_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (freqEnergy_nonneg y)]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (freqEnergy_nonneg y))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (radius_divide y) (mul_nonneg p a)]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.divide_apply
#print axioms XuGap.MagneticGrid.energy_center
#print axioms XuGap.MagneticGrid.radial_remainder
#print axioms XuGap.MagneticGrid.radius_divide
#print axioms XuGap.MagneticGrid.divide_bound
