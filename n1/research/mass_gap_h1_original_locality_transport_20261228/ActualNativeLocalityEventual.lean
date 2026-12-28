import XuGap.ActualNativeProductLimitEventual
import XuGap.ActualRapidFieldCompositePlateau
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ n, 0 < e n)
    (B D : NativeCutBlocks S e) (p q : ℕ)
    (hB : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N)
    (hD : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e D j k i‖ ≤ C*(1+(j:ℝ)+k)^q/(1+|(j:ℝ)-k|)^N)

theorem nativeActualRapidMap_locality_eventual (z : ℂ)
    (hTail : ∀ l m : ℕ, ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n, N≤n → ∀ i,
      ‖(nativePlateauProductBlock S e B D l n m).data i -
        z • (nativePlateauProductBlock S e D B l n m).data i‖ ≤ ε) :
    (nativeActualRapidMapFromWindows U S e he B hp p hB).linear
      (actualJointSpectrum U S e he hp).resolution *
    (nativeActualRapidMapFromWindows U S e he D hp q hD).linear
      (actualJointSpectrum U S e he hp).resolution =
    z • ((nativeActualRapidMapFromWindows U S e he D hp q hD).linear
      (actualJointSpectrum U S e he hp).resolution *
      (nativeActualRapidMapFromWindows U S e he B hp p hB).linear
      (actualJointSpectrum U S e he hp).resolution) := by
  apply actualRapidBandMap_locality_extension
  intro n x hx
  apply nativePlateau_product_limit_eventual U S e he hp B D p q hB hD z hTail (n+1) x
  let T := actualJointSpectrum U S e he hp
  have hF := actualAuxCut_right_sandwich U S e he T (actualJointSpectrum_continuous U S e he hp)
    n 1 (Nat.cast_nonneg n) (by norm_num) hp
  calc
    _ = scaledCut U S e he ((n+1:ℕ):ℝ) (Nat.cast_nonneg _) (T.cut n x) := by rw [hx]
    _ = _ := by simpa only [Nat.cast_add,Nat.cast_one,ContinuousLinearMap.mul_apply] using
      (DFunLike.congr_fun hF (x:Hilbert U S e he)).trans hx

#print axioms XuGap.ActualUltraPreHilbert.nativeActualRapidMap_locality_eventual
end ActualUltraPreHilbert
end XuGap
