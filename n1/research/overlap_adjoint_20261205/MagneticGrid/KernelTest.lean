import XuGap.ActualNativeBandOperatorMoments

/-!
# Applying the actual operator moments to a transported column

The Taylor remainder is tested before summing over all lifted
offsets. The second-moment majorant below is independent of the
odd width index k.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.MagneticSpin947 XuGap.MagneticGammaHermitian947
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeBandKernel
open XuGap.NativeSmoothBandSpin947 XuGap.NativeOverlapGradientSymbol947
open XuGap.ActualNativeBandOperatorMoments XuGap.ActualNativeGlobalBand
open XuGap.ActualNativeGlobalOperator

theorem constant_sum (k : ℕ) (v : Spin) :
    HasSum (fun z : Index => KOp k z v) 0 := by
  have h := (ContinuousLinearMap.apply ℂ Spin v).hasSum
    (Summable.of_norm (KOp_summable k)).hasSum
  rw [KOp_zero,map_zero] at h
  exact h

theorem axis_sum (k : ℕ) (i : Fin 4) (v : Spin) :
    HasSum (fun z : Index => KOp k z ((z i:ℂ) • v)) ((1/2:ℂ) • gamma i v) := by
  have hs : Summable (fun z : Index => (z i:ℂ) • KOp k z) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (KOp_first_summable k i)
    intro z
    simpa only [Complex.norm_intCast,Int.cast_abs] using norm_smul_le (z i:ℂ) (KOp k z)
  have g : realSlash (Pi.single i 1 : Fin 4 → ℝ) v = gamma i v := by
    rw [realSlash_apply]
    simp [Pi.single_apply,ite_smul]
  have h := (ContinuousLinearMap.apply ℂ Spin v).hasSum hs.hasSum
  rw [KOp_first] at h
  change HasSum (fun z : Index => ((z i:ℂ) • KOp k z) v)
    (((1/2:ℂ) • realSlash (Pi.single i 1 : Fin 4 → ℝ)) v) at h
  simpa only [ContinuousLinearMap.smul_apply,g,map_smul] using h

theorem affine_sum (k : ℕ) (v : Spin) (w : Fin 4 → Spin) (h : ℂ) :
    HasSum (fun z : Index => KOp k z (v + h • ∑ i, (z i:ℂ) • w i))
      ((h/2) • ∑ i, gamma i (w i)) := by
  have a := hasSum_sum (s := Finset.univ) (fun i _ => axis_sum k i (w i))
  have b := (constant_sum k v).add (a.const_smul h)
  simpa only [map_add,map_smul,map_sum,zero_add,←Finset.smul_sum,smul_smul,
    ← div_eq_mul_one_div] using b

def secondMoment : ℝ :=
  16 * globalBound * (∑' z : XuGap.ActualMagneticStripMoments.Displacement,
    (1 + XuGap.ActualMagneticStripMoments.length z)^2 *
      Real.exp (-(globalWidth/2-globalWidth/4)*XuGap.ActualMagneticStripMoments.length z))

theorem kernel_remainder (k : ℕ) (r : Index → Spin) {b : ℝ} (hb : 0 ≤ b)
    (hr : ∀ z, ‖r z‖ ≤ b*(1+indexLength z)^2) :
    Summable (fun z : Index => KOp k z (r z)) ∧
    ‖∑' z : Index, KOp k z (r z)‖ ≤ b*secondMoment := by
  let f (z : Index) := (1+indexLength z)^2 * Real.exp (globalWidth/4*indexLength z) * ‖KOp k z‖
  have hf : Summable f := KOp_weighted_summable k 2
  have bound (z : Index) : ‖KOp k z (r z)‖ ≤ b*f z := by
    have l : 0 ≤ indexLength z := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have p : 1 ≤ Real.exp (globalWidth/4 * indexLength z) :=
      Real.one_le_exp (mul_nonneg (by have := globalWidth_pos; positivity) l)
    refine ((KOp k z).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hr z) (norm_nonneg _)).trans ?_)
    unfold f
    linarith only [mul_le_mul_of_nonneg_right p
      (show 0 ≤ b*(1+indexLength z)^2*‖KOp k z‖ by positivity)]
  have sum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound (hf.mul_left b)
  refine ⟨sum.of_norm, (norm_tsum_le_tsum_norm sum).trans ?_⟩
  refine (sum.tsum_le_tsum bound (hf.mul_left b)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (KOp_weighted_uniform k 2) hb

theorem apply_transport (k : ℕ) (v : Spin) (w : Fin 4 → Spin) (h : ℂ)
    (column : Index → Spin) {b : ℝ} (hb : 0 ≤ b)
    (approximation : ∀ z, ‖column z - (v + h • ∑ i, (z i:ℂ) • w i)‖ ≤
      b*(1+indexLength z)^2) :
    Summable (fun z : Index => KOp k z (column z)) ∧
    ‖(∑' z : Index, KOp k z (column z)) - (h/2) • ∑ i, gamma i (w i)‖ ≤ b*secondMoment := by
  let r (z : Index) := column z - (v + h • ∑ i, (z i:ℂ) • w i)
  obtain ⟨hr,he⟩ := kernel_remainder k r hb approximation
  have e := hr.hasSum.add (affine_sum k v w h)
  have f : HasSum (fun z : Index => KOp k z (column z))
      ((∑' z : Index, KOp k z (r z)) + (h/2) • ∑ i, gamma i (w i)) := by
    convert e using 1
    funext z
    rw [←map_add]
    unfold r
    rw [sub_add_cancel]
  refine ⟨f.summable,?_⟩
  rw [f.tsum_eq,add_sub_cancel_right]
  exact he

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.constant_sum
#print axioms XuGap.MagneticGrid.axis_sum
#print axioms XuGap.MagneticGrid.affine_sum
#print axioms XuGap.MagneticGrid.kernel_remainder
#print axioms XuGap.MagneticGrid.apply_transport
