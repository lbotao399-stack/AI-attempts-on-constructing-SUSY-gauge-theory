import FdOsClaim

/-!
# Totality and simultaneous graph approximation for the span of the lifted words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
open scoped NNReal
open OsReflection
namespace FieldReconstruction
variable {T : Theory}

theorem lift_span {I : Type} (F : I → T.U.smooth) (E : I → T.H)
    (e : ∀ i, (F i : T.H) = E i) :
    (Submodule.span ℂ (Set.range E)).comap T.U.smooth.subtype =
      Submodule.span ℂ (Set.range F) := by
  have a : (Submodule.span ℂ (Set.range F)).map T.U.smooth.subtype =
      Submodule.span ℂ (Set.range E) := by
    rw [Submodule.map_span,← Set.range_comp]
    exact congrArg (fun f : I → T.H => Submodule.span ℂ (Set.range f)) (funext e)
  rw [← a,Submodule.comap_map_eq_of_injective T.U.smooth.subtype_injective]

theorem word_core {I : Type} (E : I → T.H) (d : Dense (Submodule.span ℂ (Set.range E) : Set T.H))
    (s : ∀ i, E i ∈ T.U.smooth) (g : PositiveCore T (Submodule.span ℂ (Set.range E))) :
    WordCore T E := by
  let F (i : I) : T.U.smooth := ⟨E i,s i⟩
  refine ⟨d,s,g,F,fun _ => rfl,?_⟩
  rw [← lift_span F E (fun _ => rfl)]
  exact g

theorem os_dense {I : Type} (S : Space I) {K : I → I → ℂ}
    (a : OsReflection.Realizes K S) :
    letI := S.normed
    letI := S.inner
    ∀ J : S.H ≃ₗᵢ[ℂ] T.H,
    Dense (Submodule.span ℂ (Set.range fun w => J (vector S w)) : Set T.H) := by
  letI := S.normed
  letI := S.inner
  intro J v
  obtain ⟨u,rfl⟩ := J.surjective v
  have j : Submodule.span ℂ (Set.range (vector S)) ≤
      (Submodule.span ℂ (Set.range fun w => J (vector S w))).comap J.toLinearEquiv.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self w)
  have m : MapsTo J (Submodule.span ℂ (Set.range (vector S)) : Set S.H)
      (Submodule.span ℂ (Set.range fun w => J (vector S w)) : Set T.H) := fun _ hx => j hx
  exact m.closure J.continuous (a.2.2.2.2 u)

#print axioms FieldReconstruction.lift_span
#print axioms FieldReconstruction.word_core
#print axioms FieldReconstruction.os_dense
end FieldReconstruction
