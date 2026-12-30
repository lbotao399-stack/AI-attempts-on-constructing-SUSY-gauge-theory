import ToVXLimit
import ToVXSwap
import ToVGEnd

/-! A finite physical averaging test gives the column rule at every word length. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords

theorem split_column : SplitClaim := by
  intro T L R M C h D J s o z c b u p q a τ e r j k g
  obtain ⟨V,f,hf,l⟩ := r
  let w := (-1 : ℂ) ^ ((R.rows a % 2) * count R p)
  refine ⟨τ,w • V,f,j,fun i => ?_⟩
  obtain ⟨d,m,n⟩ := l τ j k i u
  rw [swap_entry s o b u i p q a τ e g,m,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t =>
    (identify s z c a i u τ f hf d n w t).symm)

theorem ordered_probes : OrderedProbeClaim := by
  intro T L R M C h D J s o z c erase U k r
  refine ⟨fun b => b.val.length,fun b j => ?_⟩
  rcases peel M C U s erase k b j with m | ⟨p,q,a,τ,u,e,i,t,l,g,y,v⟩
  · exact Or.inl m
  exact Or.inr ⟨u,y,v,split_column M C h D J s o z c b u p q a τ e (r a i) t l g⟩

#print axioms GapWords.split_column
#print axioms GapWords.ordered_probes
end GapWords
