import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
namespace XuGap
/-- Cardinality bookkeeping is the essential point in the real
interior plateau recurrence. Each partition block's factor M^d
multiplies to M^(sum d), not M^(k*|J|). -/
theorem actualShortDegreeProduct (l:List (Nat×ℝ)) (M:ℝ):
    (l.map (fun z=>M^z.1*z.2)).prod=M^((l.map Prod.fst).sum)*(l.map Prod.snd).prod:=by
  induction l with
  | nil=>simp
  | cons z l ih=>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,pow_add]
    ring
#print axioms actualShortDegreeProduct
end XuGap
