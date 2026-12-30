import ToVTHeat
import ToVTEuclidean

/-! Finite compact test equations recover the full positive-time word family. -/
noncomputable section
open Set
open GoT GoT.Theory EuclideanTotal
namespace OSInsertion

theorem from_tests : FromTests := by
  intro T L P R h A b t
  obtain ⟨m,l,V,g,U,C,F,Z,o,s,a,r⟩ := t
  obtain ⟨u,p,e⟩ := profiles_of_tests a
  exact ⟨m,l,V,g,u,C,p,F,Z,o,s,e,fun x hx d => heat_from_tests (r x hx d)⟩

theorem word_tests : WordTestsClaim := by
  intro T L R h S k
  letI := S.normed
  letI := S.inner
  intro J B P m A e c
  apply full R h S k J B P m e
  intro b
  refine Submodule.span_mono ?_ (c b)
  apply Set.image_mono
  apply Set.insert_subset_insert
  exact fun w hw => from_tests P R h A w hw

theorem tests : TestsClaim := by
  intro T L R h S k
  letI := S.normed
  letI := S.inner
  intro J B P m A e c r b
  obtain ⟨d,t⟩ := word_tests R h S k J B P m e c
  exact small_consequences r b A d t

#print axioms OSInsertion.from_tests
#print axioms OSInsertion.word_tests
#print axioms OSInsertion.tests
end OSInsertion
