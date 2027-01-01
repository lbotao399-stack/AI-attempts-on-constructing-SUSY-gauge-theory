import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! Charge each genuine physical label once to an actual
structural support root. Product of true source root costs,
not counting all ambient labels. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {Label Root:Type}[DecidableEq Label][DecidableEq Root]

theorem actualOldPhysicalRootChargePresum432(J:Finset Label)(X:Finset Root)
    (anchor:Label→Root)(p:Label→ℝ)(δ:ℝ)
    (hAnchor:∀l∈J,anchor l∈X)
    (hRoot:∀x∈X,(∑l∈J.filter (fun l=>anchor l=x),p l)≤δ):
    (∑l∈J,p l)≤δ*X.card:=by
  calc
    _=∑x∈X,∑l∈J.filter (fun l=>anchor l=x),p l:=
      (Finset.sum_fiberwise_of_maps_to hAnchor p).symm
    _≤∑x∈X,δ:=Finset.sum_le_sum hRoot
    _=_:=by simp [mul_comm]

end
end Step17Source.Occupied.Marked
