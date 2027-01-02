import LiteralPatch.Tree

/-! At every prescribed output both iterated tree integrals of the undivided mark agree with the same coarse density. The gauge-dependent rows are read back and rotated before taking the fermion word. -/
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

def atOutput (w : (edges σ l → SU2) × (retained (edges σ l) → SU2)) :=
  P (slice (edges σ l) w.2) V • reading β μ σ f w

include odd rooted p hf in
theorem exact_tree :
    Integrable (atOutput σ P V β μ f) (WeightedTree.law σ l) ∧
    BlockNoise.push P (WeightedTree.signed β μ f) V =
      ∫ w, atOutput σ P V β μ f w ∂WeightedTree.law σ l := by
  let H := fun U => P U V • WeightedTree.signed β μ f U
  have e : atOutput σ P V β μ f = H ∘ (coordinates σ odd).symm :=
    funext (rotate_source σ odd P rooted V β μ f)
  rw [e]
  have a := (WeightedTree.product σ odd).symm _
  exact ⟨(a.integrable_comp_emb (coordinates σ odd).symm.measurableEmbedding).mpr
    (BlockNoise.incoming P p _ hf V),(a.integral_comp' H).symm⟩

include odd rooted p hf in
theorem both_orders :
    let F := atOutput σ P V β μ f
    let d := BlockNoise.push P (WeightedTree.signed β μ f) V
    d = (∫ t, ∫ v, F (t,v) ∂haar (retained (edges σ l)) ∂haar (edges σ l)) ∧
    d = ∫ v, ∫ t, F (t,v) ∂haar (edges σ l) ∂haar (retained (edges σ l)) := by
  haveI := TreePaths.probability (edges σ l)
  haveI := TreePaths.probability (retained (edges σ l))
  obtain ⟨h,r⟩ := exact_tree σ odd P rooted V β μ f p hf
  exact ⟨r.trans (integral_prod _ h),r.trans (integral_prod_symm _ h)⟩

end
end XuGap.LiteralPatch
#print axioms XuGap.LiteralPatch.atOutput
#print axioms XuGap.LiteralPatch.exact_tree
#print axioms XuGap.LiteralPatch.both_orders
