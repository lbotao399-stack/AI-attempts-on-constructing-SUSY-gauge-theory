import ActualSameTagFlatAggregation
import YM.CF.Tuft.Chi
set_option autoImplicit false
noncomputable section
namespace YM.CF.Py.SameTag
open Finset Fock Pastry Scree Haro
open YM.CF.Oath.SameTag Ione
open scoped BigOperators Classical Matrix
variable {N B:Side}
lemma lawSame(u0:Ket SU.Aux)(b:Bool)(V:Pane (mid N B))
    (X:Cipher (mid N B))(p q:Prism.Rock (mid N B))(A:Op SU.Slot)
    (hx:X.val=carsSame u0 b p q V A):wage_Q 2 X=X:=by
  apply up_r
  intro i hi
  rw [hx]
  unfold carsSame lineSame
  rw [crumb_sum]
  apply sum_eq_zero
  intro p' _
  rw [crumb_sum]
  apply sum_eq_zero
  intro q' _
  rw [crumb_scale,bloom_M _ _ _ hi,mul_zero]
end YM.CF.Py.SameTag
