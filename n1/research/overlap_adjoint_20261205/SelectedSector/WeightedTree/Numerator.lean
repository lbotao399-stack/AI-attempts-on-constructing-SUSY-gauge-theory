import WeightedTree.Source

/-! The physical signed numerator equals the product-space integral with rotated source rows, before taking the original vacuum ratio. The change also preserves absolute integrability. -/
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

def law (l : ℕ) [NeZero l] := (haar (edges σ l)).prod (haar (retained (edges σ l)))

include odd b in
theorem measurable : Measurable (reading β m σ F) := by
  rw [point β m σ odd]
  exact (signed_measurable β m F b).comp (coordinates σ odd).symm.measurable

include odd in
theorem numerator_exact :
    (Integrable (signed β m F) (linkMeasure (l*p)) ↔ Integrable (reading β m σ F) (law σ l)) ∧
    numerator β m k F = ∫ w, reading β m σ F w ∂law σ l := by
  have a := (product σ odd).symm _
  rw [point β m σ odd]
  exact ⟨(a.integrable_comp_emb (coordinates σ odd).symm.measurableEmbedding).symm,
    (a.integral_comp' (signed β m F)).symm⟩

include odd in
theorem by_tree (h : Integrable (signed β m F) (linkMeasure (l*p))) :
    numerator β m k F = ∫ t, ∫ v, reading β m σ F (t,v)
      ∂haar (retained (edges σ l)) ∂haar (edges σ l) := by
  haveI := TreePaths.probability (edges σ l)
  haveI := TreePaths.probability (retained (edges σ l))
  have e := numerator_exact β m σ odd F
  exact e.2.trans (integral_prod _ (e.1.mp h))

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.law
#print axioms XuGap.WeightedTree.measurable
#print axioms XuGap.WeightedTree.numerator_exact
#print axioms XuGap.WeightedTree.by_tree
