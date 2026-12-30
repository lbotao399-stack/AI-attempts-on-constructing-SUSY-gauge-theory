import DmCorner

/-!
# The diagonal density in the compressed weak closure
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
namespace DominatedState
variable {T : Theory}

theorem diagonal : Diagonal := by
  intro T s a E e F c hc h
  rw [proj_unique e]
  obtain ⟨B,⟨p,k,m⟩,_⟩ := (representation s F c hc).mp h
  obtain ⟨z,⟨w,l,_⟩,u⟩ := (image_exact s a _ (canonical T) B).mp p
  have g := (closure_exact s a _ (canonical T) z).1.mpr w
  have r : z = VacuumCorner.restrict T B := ContinuousLinearMap.ext (agree g l)
  refine ⟨z,⟨w,r.symm ▸ compressed s p k,?_⟩,?_⟩
  · intro A
    rw [← l.2 _ (fixed_proj _),entries s p]
    exact m A
  · rintro y ⟨j,_,v⟩
    have t := (closure_exact s a _ (canonical T) y).1.mpr j
    obtain ⟨C,⟨b,n,_⟩,_⟩ := isometry s y t
    have d : Represents T F C := by
      intro A
      rw [v A,← b.2 _ (fixed_proj _),entries s b.1]
    have f := unique s b.1 p d m
    subst C
    exact u y ⟨j,b,n⟩

#print axioms DominatedState.diagonal
end DominatedState
