import LiteralPatch.Average

/-! After the first step, every suffix preserves the same fine-root invariance. No restrictions on the later array sizes are needed for this identity. -/
namespace XuGap.LiteralPatch
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualRepairCompatiblePair851 ActualFrameCompletedProjector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open MeasureTheory
open TreePaths (edges slice haar retained)
open WeightedTree (reading partition restore coordinates)
variable {l m : ℕ} [NeZero l] [NeZero m] (σ : Site m → FrameOrder)
    (odd : l = 2*(l/2)+1) (P : Config (l*m) → Config m → ℝ)
    (rooted : ∀ V, TreePaths.Invariant l m (fun U => P U V))
    (V : Config m)

include rooted in
theorem suffix {k : ℕ} (Q : Config m → Config k → ℝ) (W : Config k) :
    TreePaths.Invariant l m (fun U => BlockNoise.compose P Q U W) := by
  intro g h U
  have e : P (PatchGap.gauge g U) = P U := funext fun V => rooted V g h U
  exact congrArg (fun f => BlockNoise.push Q f W) e

include odd rooted in
theorem scalar (p : BlockNoise.Transition P) (β μ : ℝ) :
    BlockNoise.push P (partition β μ) V =
      ∫ v, P (slice (edges σ l) v) V • partition β μ (slice (edges σ l) v)
        ∂haar (retained (edges σ l)) := by
  apply (TreePaths.integral σ odd (F:=fun U => P U V • partition β μ U)
    ((BlockNoise.entry P p V).smul (WeightedTree.partition_measurable β μ)) ?_).2
  intro g h U
  exact congrArg₂ (· • ·) (rooted V g h U) (WeightedTree.partition_fixed β μ g h U)

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.suffix
#print axioms XuGap.LiteralPatch.scalar
