import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace XuGap.NativePairSafeMass947
noncomputable section
open scoped BigOperators
variable {I:Type*} [Fintype I]

/-- Exact finite safe-set decomposition; no independence or uniform point
distribution of the paired kernel is needed beyond the genuine cap. -/
theorem safe_mass_lower (k:I→I→ℝ) (safe:I→I→Bool) (m cap:ℝ)
    (hk:∀ x y,k x y≤cap) (hm:m≤∑ x,∑ y,k x y):
    m-cap*((Finset.univ.filter (fun z:I×I=>safe z.1 z.2=false)).card:ℝ)≤
      ∑ x,∑ y,if safe x y then k x y else 0:=by
  classical
  let B:Finset (I×I):=Finset.univ.filter (fun z:I×I=>safe z.1 z.2=false)
  have hb:(∑ z∈B,k z.1 z.2)≤(B.card:ℝ)*cap:=by
    calc
      _≤∑ _z∈B,cap:=Finset.sum_le_sum (fun z _=>hk z.1 z.2)
      _=_:=by simp [nsmul_eq_mul]
  have hsplit:(∑ x,∑ y,k x y)=
      (∑ x,∑ y,if safe x y then k x y else 0)+(∑ z∈B,k z.1 z.2):=by
    have he:(∑ z∈B,k z.1 z.2)=∑ x,∑ y,if safe x y then 0 else k x y:=by
      unfold B
      rw [Finset.sum_filter,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      cases safe x y <;> simp
    rw [he,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    cases safe x y <;> simp
  rw [hsplit] at hm
  change m-cap*(B.card:ℝ)≤_
  nlinarith only [hb,hm,mul_comm cap (B.card:ℝ)]

end
end XuGap.NativePairSafeMass947
#print axioms XuGap.NativePairSafeMass947.safe_mass_lower
