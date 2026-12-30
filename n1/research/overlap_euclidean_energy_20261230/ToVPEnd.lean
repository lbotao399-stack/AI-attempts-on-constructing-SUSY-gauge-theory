import ToVPColumns
import ToVPDirect
import ToVPResult
import ToVIEnd

/-! Reconstruct every OS word, including the contact-corrected ones. -/
noncomputable section
open Set
open scoped InnerProductSpace
open GoT GoT.Theory EuclideanTotal
namespace OSInsertion

theorem full : FullClaim := by
  intro T L R h S k
  letI := S.normed
  letI := S.inner
  intro J B P m A e c
  have d : Dense (Submodule.span ℂ (range A) : Set T.H) := dense_atoms S J
  have gram (a b) : ⟪A a,A b⟫_ℂ = OsReflection.kernel R h a b :=
    (J.inner_map_map _ _).trans (k.2.1 a b)
  obtain ⟨D,j⟩ := ChiralValues.realizes B
  refine ⟨d,B,D,j,columns_span gram d c _ ?_⟩
  intro w hw
  apply Submodule.subset_span
  rcases hw with rfl|a
  · exact Or.inl e
  exact Or.inr (packet A _ gram d B P m w (direct P R h A w a) D j)

theorem profiles : ProfilesClaim := by
  intro T L R h S k
  letI := S.normed
  letI := S.inner
  intro J B P m A e c r b
  obtain ⟨d,t⟩ := full R h S k J B P m e c
  exact small_consequences r b A d t

#print axioms OSInsertion.full
#print axioms OSInsertion.profiles
end OSInsertion
