import ToVJClaim
import ToVXEnd

/-! Only letters of a positive word must pass the single-insertion test. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords

theorem positive_probes : PositiveClaim := by
  intro T L R M C h D J s o z c erase U k r
  refine ⟨fun b => b.val.length,fun b j => ?_⟩
  rcases peel M C U s erase k b j with m | ⟨p,q,a,τ,u,e,i,t,l,g,y,v⟩
  · exact Or.inl m
  have pos := (b.property.2 a (by rw [e]; simp)).2
  exact Or.inr ⟨u,y,v,split_column M C h D J s o z c b u p q a τ e (r a i pos) t l g⟩

#print axioms GapWords.positive_probes
end GapWords
