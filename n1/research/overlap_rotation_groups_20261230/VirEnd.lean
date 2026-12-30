import VirExists
import VirUnique

/-!
# A unique one-parameter unitary group without an input generator or analytic family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem group : GroupClaim := by
  intro H _ _ _ ι r f h
  obtain ⟨V,v⟩ := existence h
  exact ⟨V,v,fun W w => unique h w v⟩

#print axioms VirtualRotation.group
end VirtualRotation
