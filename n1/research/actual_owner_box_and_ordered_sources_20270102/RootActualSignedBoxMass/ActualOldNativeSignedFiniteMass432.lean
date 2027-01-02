import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped BigOperators
noncomputable section
theorem actualOldNativeFiniteMassEquiv432 {A B:Type}[Fintype A][Fintype B]
    (e:A≃B)(f:A→ℝ)(g:B→ℝ)(h:∀a,f a=g (e a)):
    ∑a,|f a|=∑b,|g b|:=by
  calc
    _=∑a,|g (e a)|:=Finset.sum_congr rfl (fun a _=>congrArg abs (h a))
    _= _:=Equiv.sum_comp e (fun b : B => |g b|)
#print axioms actualOldNativeFiniteMassEquiv432
