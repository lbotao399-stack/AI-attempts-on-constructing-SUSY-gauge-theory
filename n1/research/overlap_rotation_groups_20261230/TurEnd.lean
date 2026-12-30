import TurDense
import TurFixed
import OsGeneratorEnd

/-!
# Construction and uniqueness of boosts from scalar rotation identities on cone words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric OsReflection VirtualRotation
namespace ConeRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem boost : TurnClaim := by
  intro L R h M S P U k s c r b
  letI := S.normed
  letI := S.inner
  letI := S.complete
  obtain ⟨V,u,y⟩ := VirtualRotation.group (curves k s b)
  have j : Line V := ⟨u.1,u.2.1,u.2.2.1⟩
  obtain ⟨J,g⟩ := generator j
  refine ⟨V,⟨u,j,?_,J,g,fun _ a => generator_unique a g⟩,fun _ a => y _ a.1⟩
  apply fixed b.radius u (blank R c)
  intro x hx
  rw [vectors,b.empty_word _ hx]
  rfl

#print axioms ConeRotation.boost
end ConeRotation
