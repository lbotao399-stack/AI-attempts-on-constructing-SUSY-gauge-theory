import NativeSign

/-!
# Sampled band comparison with the original ordered word on all fields
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Site Slot)
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeTorusWeight (torusShift torusWeight torusWeight_ge)
open XuGap.ActualNativeQColor (COp)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignSize
variable {n : ℕ} [NeZero n] {δ : ℝ} {A : Config n}
open XuGap.ActualNativeHalfOverlapEnergy
open XuGap.ActualNativeHalfOverlapComparator

theorem sign_difference (d : 0 ≤ δ) (h : loops A δ) (q : loss δ < 1)
    (k : ℕ) (v : Fields n) :
    ‖readField n (bandDirac (sampledH k A) v) - ∑' z, meanOffset k A v z‖ ≤
      6*nativeMoment 0*(loss δ/(1-loss δ))*‖v‖ := by
  have a := nativeMoment_nonneg 0
  have b := loss_nonneg d
  have c : 0 < 1-loss δ := sub_pos.mpr q
  apply le_of_sq_le_sq _ (by positivity)
  rw [←array_energy,array_sub,mul_pow]
  change ∑ i, ‖(nativeVector n (bandDirac (reflectedBand (actualT k A)) v) -
    nativeArray (∑' z, meanOffset k A v z)) i‖^2 ≤ _
  rw [native_half,←averaged_matrix,←native_energy v]
  change ∑ i, ‖(halfOverlapMatrix n (actualT k A) *ᵥ nativeVector n v -
    bandMatrix n k (nativeU A) *ᵥ nativeVector n v) i‖^2 ≤ _
  rw [←sub_mulVec]
  exact halfOverlap_energy_error n k (nativeU A) δ d (native_norm A) (native_star A)
    (native_concat d h) q (nativeVector n v)

theorem sign_comparison (d : 0 ≤ δ) (h : loops A δ) (q : loss δ < 1)
    (k : ℕ) (v : Fields n) :
    ‖bandDirac (sampledH k A) v - word k A (asSite v)‖ ≤
      (6*nativeMoment 0*(loss δ/(1-loss δ)) + 2*δ*secondMoment)*‖v‖ := by
  rw [←(readField n).norm_map,map_sub,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (sign_difference d h q k v) (averaged_word d h k v))

theorem loss_scale (D r : ℝ) : loss (D*r) = loss D * r := by unfold loss; ring

def signPrice (D : ℝ) := 12*nativeMoment 0*loss D + 2*D*secondMoment

theorem signPrice_nonneg {D : ℝ} (hD : 0 ≤ D) : 0 ≤ signPrice D := by
  have := moment_nonneg
  have := nativeMoment_nonneg 0
  have := loss_nonneg hD
  unfold signPrice
  positivity

theorem loss_half (d : 0 ≤ δ) (q : loss δ ≤ 1/2) :
    loss δ/(1-loss δ) ≤ 2*loss δ := by
  have t : 0 < 1-loss δ := by linarith
  exact (div_le_iff₀ t).mpr (by nlinarith [loss_nonneg d])

theorem price_comparison {D : ℝ} (hD : 0 ≤ D) (h : loops A (D*(n:ℝ)⁻¹^2))
    (q : loss (D*(n:ℝ)⁻¹^2) ≤ 1/2) (k : ℕ) (v : Fields n) :
    ‖bandDirac (sampledH k A) v - word k A (asSite v)‖ ≤ signPrice D*(n:ℝ)⁻¹^2*‖v‖ := by
  have d : 0 ≤ D*(n:ℝ)⁻¹^2 := by positivity
  have a := nativeMoment_nonneg 0
  refine (sign_comparison d h (by linarith) k v).trans (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg _))
  refine (add_le_add (mul_le_mul_of_nonneg_left (loss_half d q)
    (by positivity : 0 ≤ 6*nativeMoment 0)) le_rfl).trans_eq ?_
  rw [loss_scale,signPrice]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.sign_difference
#print axioms XuGap.MagneticGrid.sign_comparison
#print axioms XuGap.MagneticGrid.loss_scale
#print axioms XuGap.MagneticGrid.signPrice_nonneg
#print axioms XuGap.MagneticGrid.loss_half
#print axioms XuGap.MagneticGrid.price_comparison
