import OsFiniteDense
import OsFiniteOrbit
import OsFiniteRead
import OsSpinEnd

/-!
# Finite-dimensional rotation orbits are total; the cone-domain version uses a scalar label identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem compact_haar (X : Type) [Group X] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X] :
    ∃ μ : Measure X, μ.IsHaarMeasure := ⟨Measure.haar,inferInstance⟩

theorem finite_dense : FiniteClaim := by
  intro H _ _ _ W c
  have ef : IsEmbedding (fun A : rotations => A.val.val) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  letI : T2Space rotations := ef.t2Space
  letI := spin_topological
  letI := spin_compact
  letI := borel rotations
  letI : BorelSpace rotations := ⟨rfl⟩
  obtain ⟨μ,hμ⟩ := compact_haar rotations
  letI := hμ
  have d : Dense ((Submodule.span ℂ (Set.univ : Set H)) : Set H) := by
    rw [Submodule.span_univ]
    exact dense_univ
  apply average_total μ c Set.univ d (finiteSpace W)
  intro v _ f b
  exact finite_average μ W c f b v

theorem cone_finite : ConeFiniteClaim := by
  intro _ _ μ _ L R M h S P U W k e r s l c p
  letI := S.normed
  letI := S.inner
  letI := S.complete
  let D := {v : S.H | ∃ w : Word R, InCone c w ∧ vector S w = v}
  have d : Dense ((Submodule.span ℂ D) : Set S.H) := (cone r c p).1
  apply average_total μ s.1.continuous D d (coneSpace S c ⊓ finiteSpace W)
  rintro _ ⟨w,q,rfl⟩ f b
  exact ⟨integral_labels e s l p w q b,finite_average μ W s.1.continuous f b _⟩

#print axioms OsReflection.compact_haar
#print axioms OsReflection.finite_dense
#print axioms OsReflection.cone_finite
end OsReflection
