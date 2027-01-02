import ActualOldNativeUniformCostEquiv432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators
noncomputable section

/-- Same literal full objective: a reindexed rooted minimizer equals
the actual unique rooted minimizer. Both original selection records
and the true root-normalization are retained. -/
theorem actualOldNativeRootedCostEquivMin432
    {I J:Type}[Fintype I][DecidableEq I][Fintype J]
    (A B:I→I→J→SU2)(E:Equiv.Perm I)(O:Equiv.Perm J)
    (hPair:∀i j o,A i j o=B (E i) (E j) (O o))(u v:I)(hRoot:E u=v)
    (f k:I→SU2)(hf:f v=1)(hk:k u=1)
    (hMinF:∀q,totalCost B (actualOldUniformReference432 J) f≤totalCost B (actualOldUniformReference432 J) q)
    (hMinK:∀q,totalCost A (actualOldUniformReference432 J) k≤totalCost A (actualOldUniformReference432 J) q)
    (hUnique:∀f k:I→SU2,f u=1→k u=1→
      (∀q,totalCost A (actualOldUniformReference432 J) f≤totalCost A (actualOldUniformReference432 J) q)→
      (∀q,totalCost A (actualOldUniformReference432 J) k≤totalCost A (actualOldUniformReference432 J) q)→f=k):
    k=f∘E:=by
  apply hUnique _ _ hk
  · simpa only [Function.comp_apply,hRoot] using hf
  · exact hMinK
  · intro q
    have he:(q∘E.symm)∘E=q:=by ext i;simp
    rw [←he,actualOldNativeUniformCostEquiv432 A B E O hPair,
      actualOldNativeUniformCostEquiv432 A B E O hPair]
    exact hMinF _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootedCostEquivMin432
