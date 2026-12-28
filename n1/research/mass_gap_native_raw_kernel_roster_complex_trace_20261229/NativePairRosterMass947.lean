import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace XuGap.NativePairRosterMass947
noncomputable section
open scoped BigOperators
variable {X I:Type*} [Fintype X] [Fintype I]

/-- Finite nonnegative product profile roster carries the safe mass.
This is solely the numerical finite sum on the same kernel. -/
theorem roster_mass_lower (k:X→X→ℝ) (safe:X→X→Bool)
    (f g:I→X→ℝ) (c:ℝ)
    (hk:∀ x y,0≤k x y) (hf:∀ i x,0≤f i x) (hg:∀ i x,0≤g i x)
    (hcover:∀ x y,safe x y=true→1≤∑ i,f i x*g i y)
    (hMass:c≤∑ x,∑ y,if safe x y then k x y else 0):
    c≤∑ i,∑ x,∑ y,f i x*g i y*k x y:=by
  apply hMass.trans
  have hswap:(∑ i:I,∑ x:X,∑ y:X,f i x*g i y*k x y)=
      ∑ x:X,∑ y:X,(∑ i:I,f i x*g i y)*k x y:=by
    calc
      _=∑ x:X,∑ i:I,∑ y:X,f i x*g i y*k x y:=Finset.sum_comm
      _=∑ x:X,∑ y:X,∑ i:I,f i x*g i y*k x y:=by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _=_:=by simp_rw [Finset.sum_mul]
  rw [hswap]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  by_cases hs:safe x y=true
  · simp only [hs,if_true]
    exact le_mul_of_one_le_left (hk x y) (hcover x y hs)
  · have hz:0≤∑ i,f i x*g i y:=Finset.sum_nonneg
        (fun i _=>mul_nonneg (hf i x) (hg i y))
    simp [hs,mul_nonneg hz (hk x y)]

end
end XuGap.NativePairRosterMass947
#print axioms XuGap.NativePairRosterMass947.roster_mass_lower
