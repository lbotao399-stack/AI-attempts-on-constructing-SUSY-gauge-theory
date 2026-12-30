import FdHeatDeriv
import FdHeatLimit

/-!
# Positive-time regularization inside a Hilbert-dense invariant subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

theorem positive_total (B : T.U.BorelCalculus) (W : Submodule ℂ T.H)
    (d : Dense (W : Set T.H)) (s : SemigroupStable T B W) :
    LocalCore.Total T.U (W.comap T.U.smooth.subtype) := by
  intro v
  refine isClosed_closure.mem_of_tendsto (boundary B v) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have m : MapsTo (B.read (heat t)) (W : Set T.H)
      (T.U.smooth.subtype '' (W.comap T.U.smooth.subtype : Set T.U.smooth)) := by
    intro u hu
    exact ⟨warm B ht u,s t ht u hu,rfl⟩
  exact m.closure (B.read (heat t)).continuous (d v)

theorem stable_span (B : T.U.BorelCalculus) {I : Type} (E : I → T.H)
    (s : ∀ t : ℝ, 0 < t → ∀ i, B.read (heat t) (E i) ∈ Submodule.span ℂ (Set.range E)) :
    SemigroupStable T B (Submodule.span ℂ (Set.range E)) := by
  intro t ht
  have u : Submodule.span ℂ (Set.range E) ≤
      (Submodule.span ℂ (Set.range E)).comap (B.read (heat t)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact s t ht i
  exact fun _ hw => u hw

#print axioms FieldReconstruction.positive_total
#print axioms FieldReconstruction.stable_span
end FieldReconstruction
