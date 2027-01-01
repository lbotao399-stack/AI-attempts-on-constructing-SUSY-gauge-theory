import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
theorem actualOldNativeOrderedStraightFactor432 {D K:Type}[Fintype D][Fintype K]
    (P b v:ℂ)(f:D→ℂ)(h:K→ℂ):
    b*(∑d:D,∑j:K,P*f d*h j*v)=P*(b*(∑d:D,f d))*(∑j:K,h j)*v:=by
  calc
    _=b*(∑d:D,(P*f d)*(∑j:K,h j)*v):=by
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum,Finset.sum_mul]
    _=b*((P*(∑d:D,f d))*(∑j:K,h j)*v):=by
      congr 1
      rw [←Finset.sum_mul,←Finset.sum_mul,←Finset.mul_sum]
    _=_:=by ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedStraightFactor432
