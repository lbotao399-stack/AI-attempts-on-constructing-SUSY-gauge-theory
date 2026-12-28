import XuGap.ActualFiniteBandUltralimitNativeWindow
import XuGap.ActualFiniteBandUltralimitNativeRapidField
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (B : NativeCutBlocks S e) (hp : ∀ n, 0 < e n)
theorem actualTrueBand_hermitian (j : ℕ) (x y : Hilbert U S e he) :
    ⟪(actualJointSpectrum U S e he hp).resolution.band j x,y⟫_ℂ =
    ⟪x,(actualJointSpectrum U S e he hp).resolution.band j y⟫_ℂ := by
  let T := actualJointSpectrum U S e he hp
  have hs : (fun p => star (sliceSymbol j p)) = sliceSymbol j := by
    funext p
    unfold sliceSymbol
    split <;> simp
  change ⟪T.read (sliceSymbol j) x,y⟫_ℂ = ⟪x,T.read (sliceSymbol j) y⟫_ℂ
  rw [T.starLaw (slice_bounded j),hs]

theorem actualTrueBand_right_upper (j : ℕ) :
    (actualJointSpectrum U S e he hp).resolution.band j *
      scaledCut U S e he (j+2) (by positivity) =
        (actualJointSpectrum U S e he hp).resolution.band j := by
  ext v
  apply ext_inner_right (𝕜 := ℂ)
  intro u
  rw [ContinuousLinearMap.mul_apply,actualTrueBand_hermitian U S e he hp j,
    scaledCut_hermitian U S e he,
    ← ContinuousLinearMap.mul_apply,actualJointSpectrum_band_upper U S e he hp,
    ← actualTrueBand_hermitian U S e he hp j]

theorem actualTrueBand_right_lower (j : ℕ) (hj : 0 < j) :
    (actualJointSpectrum U S e he hp).resolution.band j *
      scaledCut U S e he j (Nat.cast_nonneg j) = 0 := by
  ext v
  apply ext_inner_right (𝕜 := ℂ)
  intro u
  rw [ContinuousLinearMap.mul_apply,actualTrueBand_hermitian U S e he hp j,
    scaledCut_hermitian U S e he,← ContinuousLinearMap.mul_apply,
    actualJointSpectrum_band_lower U S e he hp j hj,ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.zero_apply,inner_zero_left,inner_zero_right]

theorem nativeTrueRowWindow (j k : ℕ) :
    (actualJointSpectrum U S e he hp).resolution.band j *
      nativeTrueColumn U S e he B hp k =
    (actualJointSpectrum U S e he hp).resolution.band j *
      nativeLimitWindow U S e he B j k *
      (actualJointSpectrum U S e he hp).resolution.band k := by
  let Q := (actualJointSpectrum U S e he hp).resolution.band
  let X := nativeActualLimitBlocks U S e he B
  have hU : ∀ l m : ℕ, Q l * nativeLimitBlock U S e he B (l+2) m = Q l * X.out m := by
    intro l m
    rw [← nativeActualLimitBlocks_left U S e he B,← mul_assoc]
    congr 1
    simpa only [Nat.cast_add,Nat.cast_ofNat] using actualTrueBand_right_upper U S e he hp l
  have hL : ∀ l m : ℕ, 0 < l → Q l * nativeLimitBlock U S e he B l m = 0 := by
    intro l m hl
    rw [← nativeActualLimitBlocks_left U S e he B,← mul_assoc,
      actualTrueBand_right_lower U S e he hp l hl,zero_mul]
  have hR : ∀ l m : ℕ, 0 < m → nativeLimitBlock U S e he B l m * Q m = 0 := by
    intro l m hm
    rw [← nativeLimitBlock_right U S e he B l (Nat.le_add_right m 2),mul_assoc,
      actualJointSpectrum_band_lower U S e he hp m hm,mul_zero]
  change Q j * (X.out (k+2)*Q k) = Q j * nativeLimitWindow U S e he B j k * Q k
  unfold nativeLimitWindow
  by_cases hj : j=0 <;> by_cases hk : k=0
  all_goals
    simp only [hj,hk,or_true,or_false,if_true,if_false,sub_zero,add_zero,mul_sub,mul_add,sub_mul,add_mul]
  · rw [hU,mul_assoc]
  · rw [hU,mul_assoc,mul_assoc (Q 0) (nativeLimitBlock U S e he B (0+2) k),hR _ _ (Nat.pos_of_ne_zero hk),mul_zero,sub_zero]
  · rw [hU,hL _ _ (Nat.pos_of_ne_zero hj),zero_mul,sub_zero,mul_assoc]
  · rw [hU,hL _ _ (Nat.pos_of_ne_zero hj),hL _ _ (Nat.pos_of_ne_zero hj)]
    simp only [zero_mul,sub_zero,add_zero]
    rw [mul_assoc,mul_assoc (Q j) (nativeLimitBlock U S e he B (j+2) k),hR _ _ (Nat.pos_of_ne_zero hk),mul_zero,sub_zero]

theorem nativeTrueRow_cost (j k : ℕ) (C : ℝ)
    (hC : ∀ i, ‖nativeWindowData S e B j k i‖ ≤ C) :
    ‖(actualJointSpectrum U S e he hp).resolution.band j *
       nativeTrueColumn U S e he B hp k‖ ≤ C := by
  rw [nativeTrueRowWindow]
  let Q := (actualJointSpectrum U S e he hp).resolution
  have h1 := Q.contract j
  have h2 := Q.contract k
  have h3 := nativeLimitWindow_cost U S e he B j k C hC
  exact (ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC 0)) (fun v => by
    simp only [ContinuousLinearMap.mul_apply]
    calc
      ‖Q.band j (nativeLimitWindow U S e he B j k (Q.band k v))‖ ≤
        ‖nativeLimitWindow U S e he B j k (Q.band k v)‖ := by
          simpa using (Q.band j).le_of_opNorm_le h1 _
      _ ≤ C * ‖Q.band k v‖ := (nativeLimitWindow U S e he B j k).le_of_opNorm_le h3 _
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_left (by simpa using (Q.band k).le_of_opNorm_le h2 v)
        ((norm_nonneg (nativeLimitWindow U S e he B j k)).trans h3)))

#print axioms XuGap.ActualUltraPreHilbert.actualTrueBand_hermitian
#print axioms XuGap.ActualUltraPreHilbert.actualTrueBand_right_upper
#print axioms XuGap.ActualUltraPreHilbert.actualTrueBand_right_lower
#print axioms XuGap.ActualUltraPreHilbert.nativeTrueRowWindow
#print axioms XuGap.ActualUltraPreHilbert.nativeTrueRow_cost
end ActualUltraPreHilbert
end XuGap
