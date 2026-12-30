import OsInsert
import OsMotionEnd

/-!
# The vacuum generates a dense space under Euclidean slab inserts
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection

theorem slab : SlabClaim := by
  intro L R h M b inv S a
  letI := S.normed
  letI := S.inner
  have p := fun E t (e : Inside (R := R) E t) => insertion M b inv S a e
  refine ⟨inside,p,?_⟩
  apply a.2.2.2.2.mono
  apply Submodule.span_mono
  rintro _ ⟨E,rfl⟩
  obtain ⟨t,e⟩ := inside E
  obtain ⟨O,k⟩ := p E t e
  exact ⟨E,t,e,O,k,congrArg Subtype.val k.2.2.1⟩

theorem full : FullClaim := by
  intro L R D p b M r
  obtain ⟨S,a,n,u⟩ := motion R D p M r
  exact ⟨S,a,n,u,slab M b r.invariant S a⟩

#print axioms OsReflection.slab
#print axioms OsReflection.full
end OsReflection
