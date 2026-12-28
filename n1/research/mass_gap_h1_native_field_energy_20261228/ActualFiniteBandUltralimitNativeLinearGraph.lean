import XuGap.ActualFiniteBandUltralimitNativeFromWindows
import XuGap.ActualFiniteBandUltralimitNativeTrueEventualRow
import XuGap.ActualRapidFieldLinearShellGraph
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (B : NativeCutBlocks S e) (hp : ∀ n, 0 < e n)
    (m : ℕ)
    (h : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^m/(1+|(j:ℝ)-k|)^N)
theorem nativeActualRapidMap_linear_graph (C : ℝ) (hC : 0 ≤ C)
    (hstrong : ∀ j k, ∀ᶠ i in (U : Filter ℕ),
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)/(1+|(j:ℝ)-k|)^3)
    (x : (actualJointSpectrum U S e he hp).resolution.smooth) :
    ‖(nativeActualRapidMapFromWindows U S e he B hp m h).value
      (actualJointSpectrum U S e he hp).resolution x‖^2 ≤
      (8*C)^2*‖((x+actualEnergyGenerator (actualJointSpectrum U S e he hp) x:
      (actualJointSpectrum U S e he hp).resolution.smooth):Hilbert U S e he)‖^2 := by
  apply actualRapidBandMap_linear_shell_graph _ _ C hC _ x
  intro j k v
  exact ((actualJointSpectrum U S e he hp).resolution.band j *
    nativeTrueColumn U S e he B hp k).le_of_opNorm_le
      (nativeTrueRow_eventual_cost U S e he B hp j k _ (by positivity) (hstrong j k)) v


#print axioms XuGap.ActualUltraPreHilbert.nativeActualRapidMap_linear_graph
end ActualUltraPreHilbert
end XuGap
