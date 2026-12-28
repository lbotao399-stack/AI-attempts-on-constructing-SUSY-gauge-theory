import ViewMass

/-!
# Exact squared norm summed over all centers and colors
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

open XuGap.NativeFourierGradient947 (coordinateStep)

theorem spoke_unit (A : Config n) (x : FlatSite n) (l : List Step) (u : Fiber) :
    ‖spoke A x l u‖ = ‖u‖ := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih =>
    change ‖nativeStep A x s (spoke A (torusShift n x (stepVector s)) l u)‖ = ‖u‖
    rw [nativeStep,nativeU,color_is_link,LinearIsometry.norm_map,ih]

theorem frame_exact (A : Config n) (x y : FlatSite n) (u : Fiber) :
    ‖radialFrame A x y u‖ = taper y * ‖u‖ := by
  rw [radialFrame,ContinuousLinearMap.smul_apply,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (taper_bound y).1,spoke_unit]

theorem frame_energy (A : Config n) (x y : FlatSite n) (u : Fields n) :
    ∑ j : Fin 3, ‖localColor A x j u y‖^2 = taper y^2 * ‖readField n u (x+y)‖^2 := by
  rw [←mul_pow,←frame_exact A x,PiLp.norm_sq_eq_of_L2]
  rfl

theorem collected_energy (A : Config n) (u : Fields n) :
    ∑ x : FlatSite n, ∑ j : Fin 3, ‖localColor A x j u‖^2 =
      (∑ y : FlatSite n, taper y ^ 2) * ‖u‖^2 := by
  have a (x : FlatSite n) : ∑ j, ‖localColor A x j u‖^2 =
      ∑ y, taper y^2 * ‖readField n u (x+y)‖^2 := by
    have z (j : Fin 3) : ‖localColor A x j u‖^2 = ∑ y, ‖localColor A x j u y‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [z]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => frame_energy A x y u
  simp_rw [a]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum,← (readField n).norm_map u,PiLp.norm_sq_eq_of_L2]
  exact congrArg (taper y ^ 2 * ·) (Equiv.sum_comp (Equiv.addRight y)
    (fun x => ‖readField n u x‖^2))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spoke_unit
#print axioms XuGap.MagneticGrid.frame_exact
#print axioms XuGap.MagneticGrid.frame_energy
#print axioms XuGap.MagneticGrid.collected_energy
