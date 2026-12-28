import XuGap.ActualFiniteBandUltralimitNativeCutBlocks
import XuGap.ActualLimitFieldBlocks
import XuGap.ActualCLMLeftLimit

/-! Actual native blocks supply the complete finite-band field limit. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (B : NativeCutBlocks S e)

def nativeActualLimitBlocks :
    ActualLimitBlocks (fun m : ℕ => scaledCut U S e he m (Nat.cast_nonneg m)) where
  op := nativeLimitBlock U S e he B
  right := fun n {_m _k} h => nativeLimitBlock_right U S e he B n h
  tail := nativeLimitBlock_cauchy U S e he B

theorem nativeActualLimitBlocks_left (l m : ℕ) :
    scaledCut U S e he l (Nat.cast_nonneg l) *
      (nativeActualLimitBlocks U S e he B).out m = nativeLimitBlock U S e he B l m := by
  let P := scaledCut U S e he l (Nat.cast_nonneg l)
  let X := nativeActualLimitBlocks U S e he B
  have ht := actualCLM_left_tendsto P (X.out_tendsto m)
  have hEq : ∀ᶠ n in atTop, P * X.op n m = nativeLimitBlock U S e he B l m := by
    filter_upwards [eventually_ge_atTop l] with n hn
    exact nativeLimitBlock_left U S e he B hn m
  exact tendsto_nhds_unique (ht.congr' hEq) tendsto_const_nhds


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.nativeActualLimitBlocks
#print axioms XuGap.ActualUltraPreHilbert.nativeActualLimitBlocks_left
end XuGap
