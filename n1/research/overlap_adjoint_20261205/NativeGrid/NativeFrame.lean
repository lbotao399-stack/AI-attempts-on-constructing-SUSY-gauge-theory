import NativeLoops
import WordPrice

/-!
# The isometry from the physical site fields to the reflected torus
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance fundamental)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_one adjoint_mul)
open XuGap.ActualNativeSpinColorLift
variable {n : ℕ} [NeZero n]
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeOrderedTransport
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp)
open XuGap.ActualMagneticPathTransport (displacement)
def readFiber : Fiber →ₗᵢ[ℂ] Fiber where
  toFun u := asSite.symm fun j => fromSpin (u j)
  map_add' u v := by
    apply PiLp.ext
    intro j
    exact fromSpin.map_add (u j) (v j)
  map_smul' c u := by
    apply PiLp.ext
    intro j
    exact fromSpin.map_smul c (u j)
  norm_map' u := by
    have e : ‖(asSite.symm fun j => fromSpin (u j) : Fiber)‖^2 = ‖u‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun j _ => congrArg (fun r : ℝ => r^2) (fromSpin.norm_map (u j))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

theorem readFiber_at (u : Fiber) (i : Fin 3) : readFiber u i = fromSpin (u i) := rfl

theorem readFiber_link (g : SU2) (v : Fiber) :
    readFiber (fiberAct g v) = colorLift (adMatrix g) (readFiber v) := by
  rw [←color_is_link]
  apply PiLp.ext
  intro j
  simp only [readFiber_at,colorLift_apply,map_sum,map_smul]

theorem readFiber_multiplier (k : ℕ) (z : Index) (v : Fiber) :
    readFiber (multiplier k z v) = spinLift (KOp k z) (readFiber v) := by
  apply PiLp.ext
  intro j
  rw [readFiber_at,spinLift_apply,readFiber_at]
  change fromSpin (toSpin (KOp k z (fromSpin (v j)))) = _
  exact (LinearIsometryEquiv.ofSurjective toSpin spin_surjective).symm_apply_apply _

def readField (n : ℕ) [NeZero n] : Fields n →ₗᵢ[ℂ] Grid (FlatSite n) Fiber where
  toFun v := asSite.symm fun x => readFiber (v ((neutralSite n).symm x))
  map_add' v w := by
    apply PiLp.ext
    intro x
    exact readFiber.map_add _ _
  map_smul' c v := by
    apply PiLp.ext
    intro x
    exact readFiber.map_smul _ _
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
      ←Equiv.sum_comp (neutralSite n).symm (fun x => ‖v x‖^2)]
    exact Finset.sum_congr rfl fun _ _ =>
      congrArg (fun r : ℝ => r^2) (readFiber.norm_map _)

theorem readField_eval (v : Fields n) (x : FlatSite n) :
    readField n v x = readFiber (v ((neutralSite n).symm x)) := rfl

theorem readField_at (v : Fields n) (x : Site n) :
    readField n v (neutralSite n x) = readFiber (v x) := by
  rw [readField_eval,Equiv.symm_apply_apply]

theorem read_along (A : Config n) (v : Fields n) (l : List Step) (x : Site n) :
    readFiber (along A (asSite v) l x) =
      gridPath n (nativeStep A) (neutralSite n x) (l.map turnStep)
        (readField n v (torusShift n (neutralSite n x)
          (displacement stepVector (l.map turnStep)))) := by
  induction l generalizing x with
  | nil => rw [List.map_nil,gridPath,ContinuousLinearMap.one_apply,
      show displacement stepVector [] = 0 by simp [displacement],torusShift_zero,readField_at]; rfl
  | cons s l ih =>
    have e : displacement stepVector (turnStep s :: l.map turnStep) =
        stepVector (turnStep s) + displacement stepVector (l.map turnStep) := by
      simp [displacement]
    rw [along,readFiber_link,ih,List.map_cons,e,←torusShift_add,gridPath,shift_neighbor,
      nativeStep_at,ContinuousLinearMap.mul_apply]

theorem read_offset (k : ℕ) (A : Config n) (v : Fields n) (z : Index) (x : FlatSite n) :
    readField n (offset k A v z) x = spinLift (KOp k z)
      (gridPath n (nativeStep A) x (readPath z) (readField n v (torusShift n x z))) := by
  obtain ⟨y,rfl⟩ := (neutralSite n).surjective x
  rw [readField_at]
  change readFiber (multiplier k z (along A (asSite v) (shortest (winding z)) y)) = _
  rw [readFiber_multiplier,read_along,←readPath,read_end]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.readFiber_at
#print axioms XuGap.MagneticGrid.readFiber_link
#print axioms XuGap.MagneticGrid.readFiber_multiplier
#print axioms XuGap.MagneticGrid.readField_eval
#print axioms XuGap.MagneticGrid.readField_at
#print axioms XuGap.MagneticGrid.read_along
#print axioms XuGap.MagneticGrid.read_offset
