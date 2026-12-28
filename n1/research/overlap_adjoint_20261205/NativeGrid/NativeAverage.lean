import NativeFrame
import KernelSum

/-!
# Uniform single-word to order-average estimate on the full lattice field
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
open XuGap.ActualNativeBandKernel (KOp_weighted_summable KOp_weighted_uniform)
open XuGap.ActualNativeBandOperatorMoments (KOp_summable)

def meanOffset (k : ℕ) (A : Config n) (v : Fields n) (z : Index) : Grid (FlatSite n) Fiber :=
  asSite.symm fun x => spinLift (KOp k z)
    (orderTransport n (nativeStep A) x z (readField n v (torusShift n x z)))

theorem mean_value (k : ℕ) (A : Config n) (v : Fields n) (z : Index) (x : FlatSite n) :
    meanOffset k A v z x = spinLift (KOp k z)
      (orderTransport n (nativeStep A) x z (readField n v (torusShift n x z))) := rfl

theorem shifted_bound (z : Index) (v : Fields n) (w : Grid (FlatSite n) Fiber)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, ‖w x‖ ≤ b*‖readField n v (torusShift n x z)‖) :
    ‖w‖ ≤ b*‖v‖ := by
  let σ := Equiv.addRight (fun i => (z i : ZMod n))
  rw [←(readField n).norm_map v]
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,
    ←Equiv.sum_comp σ (fun x => ‖readField n v x‖^2),Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => (pow_le_pow_left₀ (norm_nonneg _) (h x) 2).trans_eq
    (mul_pow _ _ _)

theorem mean_series (k : ℕ) (A : Config n) (v : Fields n) : Summable (meanOffset k A v) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    ((KOp_summable k).mul_right ‖v‖)
  apply shifted_bound z v _ (norm_nonneg _)
  intro x
  let T := orderTransport n (nativeStep A) x z
  let u := readField n v (torusShift n x z)
  refine ((spinLift (KOp k z)).le_opNorm (T u)).trans
    (mul_le_mul (spinLift_norm _) ?_ (norm_nonneg _) (norm_nonneg _))
  exact (T.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _)
    (orderTransport_norm n _ (native_norm A) x z))

theorem lift_chord (T W : Fiber →L[ℂ] Fiber) (K : Spin →L[ℂ] Spin) (u : Fiber)
    {r : ℝ} (h : ‖T-W‖ ≤ r) :
    ‖spinLift K (T u) - spinLift K (W u)‖ ≤ ‖K‖*r*‖u‖ := by
  have e := (spinLift K).le_opNorm ((T-W) u)
  have f := ((T-W).le_opNorm u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have g := e.trans (mul_le_mul (spinLift_norm K) f (norm_nonneg _) (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,map_sub,←mul_assoc] at g
  exact g

theorem mean_difference {δ : ℝ} {A : Config n} (hδ : 0 ≤ δ) (h : loops A δ)
    (k : ℕ) (v : Fields n) (z : Index) :
    ‖meanOffset k A v z - readField n (offset k A v z)‖ ≤
      (2*δ*‖v‖) * absoluteWeight k z := by
  have hz := index_nonneg z
  refine (shifted_bound z v _ (by positivity : 0 ≤ ‖KOp k z‖*(2*δ*indexLength z^2)) ?_).trans ?_
  · intro x
    rw [PiLp.sub_apply,read_offset,mean_value]
    exact lift_chord _ _ (KOp k z) _ (read_comparison hδ h x z)
  · have b : indexLength z ^ 2 * ‖KOp k z‖ ≤ absoluteWeight k z :=
      (mul_le_mul_of_nonneg_right (by nlinarith : indexLength z ^ 2 ≤ (1+indexLength z)^2)
        (norm_nonneg _)).trans (weight_dominates k z)
    exact (show ‖KOp k z‖*(2*δ*indexLength z^2)*‖v‖ =
      (2*δ*‖v‖)*(indexLength z^2*‖KOp k z‖) by ring).trans_le
        (mul_le_mul_of_nonneg_left b (by positivity))

theorem averaged_word {δ : ℝ} {A : Config n} (hδ : 0 ≤ δ) (h : loops A δ)
    (k : ℕ) (v : Fields n) :
    ‖(∑' z, meanOffset k A v z) - readField n (word k A (asSite v))‖ ≤
      2*δ*secondMoment*‖v‖ := by
  rw [word_sum]
  have w := (readField n).toContinuousLinearMap.hasSum (lift_summable k A v).hasSum
  change HasSum (fun z => readField n (offset k A v z)) (readField n (∑' z, offset k A v z)) at w
  have d := (mean_series k A v).hasSum.sub w
  have a : Summable (absoluteWeight k) := KOp_weighted_summable k 2
  have r := a.mul_left (2*δ*‖v‖)
  have s := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (mean_difference hδ h k v) r
  rw [←d.tsum_eq]
  refine (norm_tsum_le_tsum_norm s).trans
    ((s.tsum_le_tsum (mean_difference hδ h k v) r).trans ?_)
  rw [tsum_mul_left]
  have c : ∑' z, absoluteWeight k z ≤ secondMoment := KOp_weighted_uniform k 2
  exact (mul_le_mul_of_nonneg_left c
    (by positivity : 0 ≤ 2*δ*‖v‖)).trans_eq (by ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mean_value
#print axioms XuGap.MagneticGrid.shifted_bound
#print axioms XuGap.MagneticGrid.mean_series
#print axioms XuGap.MagneticGrid.lift_chord
#print axioms XuGap.MagneticGrid.mean_difference
#print axioms XuGap.MagneticGrid.averaged_word
