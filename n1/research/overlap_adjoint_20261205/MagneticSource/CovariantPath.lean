import ViewDifference

/-!
# A counting-norm bound for every signed displacement, including winding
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

theorem edge_combine {w t : ℝ} (p : 0 ≤ D) (q : 0 ≤ w) (a : 0 ≤ t) :
    1024*(freeCost*(w + 2*frameCost D*t*secondMoment) + 2*frameCost D*t) ≤
      edgeCost D*(w+t) := by
  have k := frameCost_pos p
  have r := freeCost_nonneg
  have m := moment_nonneg
  unfold edgeCost
  linarith only [mul_nonneg r a,mul_nonneg k.le q,
    mul_nonneg (mul_nonneg (mul_nonneg r k.le) m) q]

theorem covariant_step (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (m : ℕ) (s : Step) (v : Fields n) :
    ‖pathField A [s] v - v‖ ≤ edgeCost D*(‖word m A (asSite v)‖+(n:ℝ)⁻¹*‖v‖) := by
  have k := frameCost_pos p
  have r := freeCost_nonneg
  have z := moment_nonneg
  have e := collect_views hn A (pathField A [s] v - v)
    (h:=fun x j => view_change hn p h m x j s v) (by positivity)
  refine e.trans ?_
  rw [mul_assoc (2*frameCost D) (n:ℝ)⁻¹]
  exact edge_combine p (norm_nonneg _) (by positivity)

theorem path_cons_step (A : Config n) (v : Fields n) (s : Step) (l : List Step) :
    pathField A (s::l) v - pathField A [s] v =
      pathField A [s] (pathField A l v - v) := by
  apply PiLp.ext
  intro x
  change fiberAct (carry A x s) (pathField A l v (neighbor x s)) -
    fiberAct (carry A x s) (v (neighbor x s)) =
    fiberAct (carry A x s) (pathField A l v (neighbor x s) - v (neighbor x s))
  rw [map_sub]

theorem covariant_path (hn : 8 ≤ n) (p : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (m : ℕ) (l : List Step) (v : Fields n) :
    ‖pathField A l v - v‖ ≤ l.length*(edgeCost D*(‖word m A (asSite v)‖+(n:ℝ)⁻¹*‖v‖)) := by
  induction l with
  | nil => rw [show pathField A [] v = v from rfl,sub_self,norm_zero,List.length_nil,
      Nat.cast_zero,zero_mul]
  | cons s l ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub _ (pathField A [s] v) _).trans ?_
    rw [path_cons_step,path_isometry,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ih (covariant_step hn p h m s v)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.edge_combine
#print axioms XuGap.MagneticGrid.covariant_step
#print axioms XuGap.MagneticGrid.path_cons_step
#print axioms XuGap.MagneticGrid.covariant_path
