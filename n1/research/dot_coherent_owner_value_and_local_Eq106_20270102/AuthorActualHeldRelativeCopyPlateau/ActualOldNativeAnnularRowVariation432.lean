import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! A whole finite physical row difference follows from the true
simultaneous l1 derivative price along the same interval. Fixed
endpoint signs avoid summing independent maxima on each entry,
and no physical volume factor is introduced. -/
namespace Step17Source.Occupied.Marked
open Set
open scoped BigOperators
noncomputable section

theorem actualOldNativeRowVariationL1_432
    {I:Type}[Fintype I]
    (f f1:ℝ→I→ℝ)(B:ℝ)(hB:0≤B)
    (hD:∀s∈Icc (0:ℝ) 1,∀i:I,HasDerivAt (fun u=>f u i) (f1 s i) s)
    (hRow:∀s∈Icc (0:ℝ) 1,∑i,|f1 s i|≤B):
    ∑i,|f 1 i-f 0 i|≤B:=by
  let σ:I→ℝ:=fun i=>if 0≤f 1 i-f 0 i then 1 else -1
  let F:=fun s:ℝ=>∑i,σ i*f s i
  have hσ(i:I):|σ i|=1:=by unfold σ;split <;> norm_num
  have hD1:∀s∈Icc (0:ℝ) 1,HasDerivWithinAt F (∑i,σ i*f1 s i) (Icc (0:ℝ) 1) s:=by
    intro s hs
    exact (HasDerivAt.fun_sum (fun i _=>(hD s hs i).const_mul (σ i))).hasDerivWithinAt
  have h1:∀s∈Ico (0:ℝ) 1,‖(∑i,σ i*f1 s i)‖≤B:=by
    intro s hs
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw [abs_mul,hσ,one_mul]
    exact hRow s (Ico_subset_Icc_self hs)
  have hh:=norm_image_sub_le_of_norm_deriv_le_segment_01' hD1 h1
  rw [Real.norm_eq_abs] at hh
  have he:F 1-F 0=∑i,|f 1 i-f 0 i|:=by
    unfold F
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [←mul_sub]
    unfold σ
    split
    · rename_i h
      rw [one_mul,abs_of_nonneg h]
    · rename_i h
      rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]
  rw [he,abs_of_nonneg (by positivity)] at hh
  exact hh
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRowVariationL1_432
