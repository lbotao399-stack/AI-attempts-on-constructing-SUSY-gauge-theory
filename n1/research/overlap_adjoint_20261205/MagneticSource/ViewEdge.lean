import ViewCollect

/-!
# The original oriented edge at every radial center
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site)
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

def pathField (A : Config n) (l : List Step) (v : Fields n) : Fields n :=
  asSite.symm (along A (asSite v) l)

theorem path_value (A : Config n) (l : List Step) (v : Fields n) (x : Site n) :
    pathField A l v x = along A (asSite v) l x := rfl

theorem path_isometry (A : Config n) (l : List Step) (v : Fields n) :
    ‖pathField A l v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,←Equiv.sum_comp (moveBy l)
    (fun x => ‖v x‖^2)]
  exact sum_congr rfl fun x _ => congrArg (fun r : ℝ => r^2) (along_norm A (asSite v) l x)

theorem read_step (A : Config n) (s : Step) (v : Fields n) (y : FlatSite n) :
    readField n (pathField A [s] v) y =
    nativeStep A y (turnStep s) (readField n v (torusShift n y (stepVector (turnStep s)))) := by
  obtain ⟨x,rfl⟩ := (neutralSite n).surjective y
  rw [shift_neighbor,readField_at,readField_at,path_value,along,along,readFiber_link,nativeStep_at]
  rfl

theorem local_step_error (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (x y : FlatSite n) (j : Fin 3) (s : Step) (v : Fields n) :
    ‖(moveOne (flatSteps n) (turnStep s) (localColor A x j v) -
         localColor A x j (pathField A [s] v)) y‖ ≤
      2*frameCost D*(n:ℝ)⁻¹ * ‖readField n v (torusShift n (x+y) (stepVector (turnStep s)))‖ := by
  rw [PiLp.sub_apply,flat_move,local_value,local_value,read_step]
  have a := (radial_edge hn p h x y (turnStep s)).trans (radial_loss p y)
  let w := readField n v (torusShift n (x+y) (stepVector (turnStep s)))
  let F := radialFrame A x (torusShift n y (stepVector (turnStep s))) -
    radialFrame A x y * nativeStep A (x+y) (turnStep s)
  refine le_trans ?_ (((F.le_opNorm w).trans (mul_le_mul_of_nonneg_right a (norm_nonneg w))))
  refine le_trans ?_ (PiLp.norm_apply_le (F w) j)
  unfold F w
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,PiLp.sub_apply,shift_add_left]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.path_value
#print axioms XuGap.MagneticGrid.path_isometry
#print axioms XuGap.MagneticGrid.read_step
#print axioms XuGap.MagneticGrid.local_step_error
