import LiteralPatch.Center

/-! Reduce the transition before evaluating the source slots. The transition sees only the retained coordinates even when the inserted source is gauge dependent. -/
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

include odd rooted in
theorem retain (t : edges σ l → SU2) (v : retained (edges σ l) → SU2) :
    P (restore σ l (t,v)) V = P (slice (edges σ l) v) V := by
  rw [← WeightedTree.restored σ odd t v]
  exact ((rooted V) _ (TreePaths.rooted σ _ odd) _).symm

variable {k : ℕ} (β μ : ℝ) (f : Config (l*m) → Fin k → Slot (l*m) → ℂ)

include odd rooted in
theorem rotate_source (w : (edges σ l → SU2) × (retained (edges σ l) → SU2)) :
    P (slice (edges σ l) w.2) V • reading β μ σ f w =
    P ((coordinates σ odd).symm w) V • WeightedTree.signed β μ f ((coordinates σ odd).symm w) := by
  rcases w with ⟨t,v⟩
  rw [WeightedTree.evaluate β μ σ odd,← retain σ odd P rooted V]
  rfl

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.retain
#print axioms XuGap.LiteralPatch.rotate_source
