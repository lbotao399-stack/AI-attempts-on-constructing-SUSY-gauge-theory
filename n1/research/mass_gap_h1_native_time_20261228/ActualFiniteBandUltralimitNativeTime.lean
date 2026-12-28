import XuGap.ActualFiniteBandUltralimitNativeTimeCore
import XuGap.ActualTimeCoreExtension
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

theorem nativeTime_exact (h : ∀ l m i, S.read (auxSymbol (actualPlateauMoment l) (e i)) * B.data l m i -
      B.data l m i * S.read (auxSymbol (actualPlateauMoment m) (e i)) = D.data l m i) :
    gradedAction (actualN (actualJointSpectrum U S e he hp)) false
      ((nativeActualRapidMapFromWindows U S e he B hp p hB).linear
        (actualJointSpectrum U S e he hp).resolution) =
    (nativeActualRapidMapFromWindows U S e he D hp q hD).linear
      (actualJointSpectrum U S e he hp).resolution := by
  apply actualTimeCore_extension
  intro n x hx
  apply nativeTimeCore_exact U S e he hp B D p q hB hD h (n+1) x
  let T := actualJointSpectrum U S e he hp
  have hF := actualAuxCut_right_sandwich U S e he T (actualJointSpectrum_continuous U S e he hp)
    n 1 (Nat.cast_nonneg n) (by norm_num) hp
  calc
    _ = scaledCut U S e he ((n+1:ℕ):ℝ) (Nat.cast_nonneg _) (T.cut n x) := by rw [hx]
    _ = _ := by simpa only [Nat.cast_add,Nat.cast_one,ContinuousLinearMap.mul_apply] using
      (DFunLike.congr_fun hF (x:Hilbert U S e he)).trans hx

#print axioms XuGap.ActualUltraPreHilbert.nativeTime_exact
end ActualUltraPreHilbert
end XuGap
