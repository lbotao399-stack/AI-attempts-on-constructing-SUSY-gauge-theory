import ToVIPacket
import ToVICover
import ToVSEnd

/-! The positive-time reflection quotient supplies both real-word totality
and Hilbert separability once the scalar insertion tests have been checked. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace
open GoT GoT.Theory EuclideanTotal
namespace OSInsertion

theorem reflection : ReflectionClaim := by
  intro T L R h S k
  letI := S.normed
  letI := S.inner
  intro J B P m A K G e cover
  have d : Dense (Submodule.span ℂ (range A) : Set T.H) := dense_atoms S J
  have gram (a b) : ⟪A a,A b⟫_ℂ = K a b := (J.inner_map_map _ _).trans (k.2.1 a b)
  refine ⟨d,?_,?_⟩
  · exact reduce (J.toLinearEquiv.toLinearMap.comp S.read)
      (J.surjective.denseRange.comp S.dense J.continuous)
      (fun c => (J.inner_map_map _ _).trans (k.1 c c)) cover
  obtain ⟨D,j⟩ := ChiralValues.realizes B
  refine ⟨B,D,j,?_⟩
  rintro ⟨w,hw⟩
  apply Submodule.subset_span
  rcases hw with rfl|a
  · exact Or.inl e
  exact Or.inr (packet A K gram d B P m w a D j)

theorem core : CoreClaim := by
  intro T L R h S k
  letI := S.normed
  letI := S.inner
  intro J B P m A K G e cover r b
  obtain ⟨_,d,a⟩ := reflection R h S k J B P m e cover
  exact small_consequences r b (fun w : G => A w) d a

#print axioms OSInsertion.reflection
#print axioms OSInsertion.core
end OSInsertion
