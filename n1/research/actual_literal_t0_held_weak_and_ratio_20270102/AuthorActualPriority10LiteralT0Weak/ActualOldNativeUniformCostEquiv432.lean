import OriginalActualFrameRowMinimizer851
import ActualOldNativeRawTagWeightCore432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators
noncomputable section

/-- Exact literal full pair objective under simultaneous label and
order reindexing. No group frame choice or existence is assumed. -/
theorem actualOldNativeUniformCostEquiv432
    {I J:Type}[Fintype I][DecidableEq I][Fintype J]
    (A B:I→I→J→SU2)(E:Equiv.Perm I)(O:Equiv.Perm J)
    (hPair:∀i j o,A i j o=B (E i) (E j) (O o))(f:I→SU2):
    totalCost A (actualOldUniformReference432 J) (f∘E)=
      totalCost B (actualOldUniformReference432 J) f:=by
  unfold totalCost
  apply Fintype.sum_equiv E
  intro i
  apply Fintype.sum_equiv E
  intro j
  unfold pairCost
  apply Fintype.sum_equiv O
  intro o
  rw [hPair]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeUniformCostEquiv432
