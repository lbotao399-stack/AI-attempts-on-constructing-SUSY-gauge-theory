import LiteralPatch.Integrate

/-! Choose one axis order independently at each physical coarse site. At fixed coarse field, every complete tree assignment gives exactly the same integral, so the average keeps the full value. -/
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
variable {k : ℕ} (β μ : ℝ) (f : Config (l*m) → Fin k → Slot (l*m) → ℂ)
    (p : BlockNoise.Transition P)
    (hf : Integrable (WeightedTree.signed β μ f) (linkMeasure (l*m)))

omit [NeZero l] [NeZero m] in
theorem orders (m : ℕ) :
    (∑ ρ : Site m → FrameOrder, ∏ y, actualOldUniformReference432 FrameOrder (ρ y)) = 1 := by
  rw [← Fintype.prod_sum]
  simp_rw [actualOldUniformReferenceUnit432]
  simp

omit [NeZero l] [NeZero m] in
theorem average {m : ℕ} {E : Type} [AddCommMonoid E] [Module ℝ E]
    (F : (Site m → FrameOrder) → E) (v : E) (h : ∀ ρ, F ρ = v) :
    (∑ ρ, (∏ y, actualOldUniformReference432 FrameOrder (ρ y)) • F ρ) = v := by
  simp_rw [h]
  rw [← Finset.sum_smul,orders,one_smul]

include odd rooted p hf in
theorem random_tree :
    (∑ ρ : Site m → FrameOrder, (∏ y, actualOldUniformReference432 FrameOrder (ρ y)) •
      (∫ v, ∫ t, atOutput ρ P V β μ f (t,v)
        ∂haar (edges ρ l) ∂haar (retained (edges ρ l)))) =
    BlockNoise.push P (WeightedTree.signed β μ f) V :=
  average _ _ (fun ρ => (both_orders ρ odd P rooted V β μ f p hf).2.symm)

include odd rooted p hf in
theorem invariant_tree (c : WeightedTree.Covariant f) :
    BlockNoise.push P (WeightedTree.signed β μ f) V =
      ∫ v, P (slice (edges σ l) v) V • WeightedTree.signed β μ f (slice (edges σ l) v)
        ∂haar (retained (edges σ l)) := by
  haveI := TreePaths.probability (edges σ l)
  rw [(both_orders σ odd P rooted V β μ f p hf).2]
  simp only [atOutput,WeightedTree.independent β μ σ odd f _ _ c,integral_const,
    probReal_univ,one_smul]

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.orders
#print axioms XuGap.LiteralPatch.average
#print axioms XuGap.LiteralPatch.random_tree
#print axioms XuGap.LiteralPatch.invariant_tree
