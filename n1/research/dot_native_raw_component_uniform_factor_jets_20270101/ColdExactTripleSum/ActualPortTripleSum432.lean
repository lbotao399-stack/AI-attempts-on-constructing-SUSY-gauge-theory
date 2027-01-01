import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
namespace Paper
open Finset
open scoped BigOperators
theorem actualPortTripleSum432 {A B C E:Type*}[Fintype A][Fintype B][Fintype C][AddCommMonoid E]
    (F:A×B×C→E):
    (∑x,F x)=∑a,∑b,∑c,F (a,b,c):=by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a ha
  exact Fintype.sum_prod_type _
end Paper
#print axioms Paper.actualPortTripleSum432
