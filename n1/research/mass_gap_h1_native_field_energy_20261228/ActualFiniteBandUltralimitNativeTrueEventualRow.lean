import XuGap.ActualFiniteBandUltralimitNativeTrueRow
import XuGap.ActualFiniteBandUltralimitNativeEventualWindow
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (B : NativeCutBlocks S e) (hp : ∀ n, 0 < e n)
theorem nativeTrueRow_eventual_cost (j k : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hlim : ∀ᶠ i in (U : Filter ℕ), ‖nativeWindowData S e B j k i‖ ≤ C) :
    ‖(actualJointSpectrum U S e he hp).resolution.band j *
       nativeTrueColumn U S e he B hp k‖ ≤ C := by
  rw [nativeTrueRowWindow]
  let Q := (actualJointSpectrum U S e he hp).resolution
  have h1 := Q.contract j
  have h2 := Q.contract k
  have h3 := nativeLimitWindow_eventual_cost U S e he B j k C hC hlim
  exact (ContinuousLinearMap.opNorm_le_bound _ hC (fun v => by
    simp only [ContinuousLinearMap.mul_apply]
    calc
      ‖Q.band j (nativeLimitWindow U S e he B j k (Q.band k v))‖ ≤
        ‖nativeLimitWindow U S e he B j k (Q.band k v)‖ := by
          simpa using (Q.band j).le_of_opNorm_le h1 _
      _ ≤ C * ‖Q.band k v‖ := (nativeLimitWindow U S e he B j k).le_of_opNorm_le h3 _
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_left (by simpa using (Q.band k).le_of_opNorm_le h2 v)
        ((norm_nonneg (nativeLimitWindow U S e he B j k)).trans h3)))


#print axioms XuGap.ActualUltraPreHilbert.nativeTrueRow_eventual_cost
end ActualUltraPreHilbert
end XuGap
