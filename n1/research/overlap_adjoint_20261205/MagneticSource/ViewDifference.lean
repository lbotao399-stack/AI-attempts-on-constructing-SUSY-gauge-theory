import ViewEdge

/-!
# Comparing the signed covariant step to the localized free difference
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Op Slot)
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

theorem view_step_cost (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (x : FlatSite n) (j : Fin 3) (s : Step) (v : Fields n) :
    ‖moveOne (flatSteps n) (turnStep s) (localColor A x j v) -
         localColor A x j (pathField A [s] v)‖ ≤ 2*frameCost D*(n:ℝ)⁻¹*‖v‖ := by
  have b := frameCost_pos p
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,←shifted_norm v x (stepVector (turnStep s)),mul_sum]
  exact sum_le_sum fun y _ => by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (local_step_error hn p h x y j s v) _

theorem step_norm (u : FlatGrid n) (s : Step) :
    ‖moveOne (flatSteps n) s u - u‖ = ‖delta (flatSteps n s.1) u‖ := by
  rcases s with ⟨i,_|_⟩
  · exact delta_reverse (flatSteps n i) u
  · rfl

def edgeCost (D : ℝ) := 1024*(freeCost*(1+2*frameCost D*secondMoment)+2*frameCost D)

theorem edgeCost_nonnegative (p : 0 ≤ D) : 0 ≤ edgeCost D := by
  have a := freeCost_nonneg
  have b := frameCost_pos p
  have c := moment_nonneg
  unfold edgeCost
  positivity

theorem view_change (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (m : ℕ) (x : FlatSite n) (j : Fin 3) (s : Step) (v : Fields n) :
    ‖localColor A x j (pathField A [s] v - v)‖ ≤
      freeCost*(‖word m A (asSite v)‖ + 2*frameCost D*(n:ℝ)⁻¹*‖v‖*secondMoment) +
        2*frameCost D*(n:ℝ)⁻¹*‖v‖ := by
  rw [map_sub,norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (moveOne (flatSteps n) (turnStep s) (localColor A x j v)) _).trans
      (add_le_add ?_ (view_step_cost hn p h x j s v))
  rw [norm_sub_rev,step_norm]
  exact localized_step hn p h m x j v (turnStep s).1

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.view_step_cost
#print axioms XuGap.MagneticGrid.step_norm
#print axioms XuGap.MagneticGrid.edgeCost_nonnegative
#print axioms XuGap.MagneticGrid.view_change
