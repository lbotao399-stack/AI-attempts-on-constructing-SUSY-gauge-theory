import WeightedTree.Numerator

/-! At a root-covariant family every source row remains attached to the original word and the eliminated array integrates out. This is a sufficient condition, not imposed on arbitrary rows. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)
open TreePaths (edges retained haar slice frame readback depend separate)
open ActualU1GaugeContinuityU01 (gaugeDensity_continuous)
variable {l p k : ℕ} [NeZero l] [NeZero p]
    (σ : Site p → Equiv.Perm (Fin 4)) (odd : l = 2*(l/2)+1)
    (F : Config (l*p) → Fin k → Slot (l*p) → ℂ)
    (b : ∀ j i, Measurable (fun A => F A j i))
variable (A : Config (l*p)) (t : edges σ l → SU2) (v : retained (edges σ l) → SU2)
open TreePaths (fill reduced)

def Covariant : Prop :=
  ∀ g : Site (l*p) → SU2, TreePaths.fixed (l:=l) (m:=p) g → ∀ A i,
    F (PatchGap.gauge g A) i = groupMatrix (l*p) 4 g *ᵥ F A i

theorem fixed_word (h : Covariant F) : TreePaths.Invariant l p (signed β m F) := by
  intro g hg A
  unfold signed
  rw [density,funext (h g hg A),word]

include odd in
theorem independent (h : Covariant F) :
    reading β m σ F (t,v) = signed β m F (slice (edges σ l) v) := by
  rw [evaluate β m σ odd,← restored σ odd]
  exact (fixed_word β m F h _ (TreePaths.rooted σ _ odd) _).symm

include odd b in
theorem covariant (h : Covariant F) :
    (Integrable (signed β m F) (linkMeasure (l*p)) ↔
      Integrable (signed β m F ∘ slice (edges σ l)) (haar (retained (edges σ l)))) ∧
    numerator β m k F = ∫ v, signed β m F (slice (edges σ l) v) ∂haar (retained (edges σ l)) :=
  TreePaths.integral σ odd (signed_measurable β m F b) (fixed_word β m F h)

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.Covariant
#print axioms XuGap.WeightedTree.fixed_word
#print axioms XuGap.WeightedTree.independent
#print axioms XuGap.WeightedTree.covariant
