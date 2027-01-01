import TargetFree.Planes

/-! An explicit Cauchy–Binet calculation for the even two-point matrix. -/

namespace TargetFree
open Matrix
noncomputable section

theorem compound_mul (A B : Matrix Axis Axis ℂ) :
    compound (A * B) = compound A * compound B := by
  ext i j
  let f (x y : Axis) := (A i.val.1 x * B x j.val.1) * (A i.val.2 y * B y j.val.2)
    - (A i.val.1 x * B x j.val.2) * (A i.val.2 y * B y j.val.1)
  have e : ∀ x, f x x = 0 := by intro x; dsimp [f]; ring
  have h : compound (A * B) i j = ∑ x, ∑ y, f x y := by
    simp only [compound, of_apply, mul_apply, f, Finset.sum_mul_sum, Finset.sum_sub_distrib]
  rw [h,pair_sum f e,mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [compound, of_apply, f]
  ring

theorem compound_one : compound 1 = 1 := by
  ext i j
  have cross : i.val.1 = j.val.2 → i.val.2 ≠ j.val.1 := by
    intro a b
    have h := i.property
    rw [a,b] at h
    exact j.property.not_gt h
  have diag : i = j ↔ i.val.1 = j.val.1 ∧ i.val.2 = j.val.2 :=
    Subtype.ext_iff.trans Prod.ext_iff
  simp only [compound, of_apply, one_apply, diag]
  by_cases h : i.val.1 = j.val.2
  · rw [if_pos h, if_neg (cross h)]
    by_cases a : i.val.1 = j.val.1 <;> simp [a]
  · by_cases a : i.val.1 = j.val.1 <;> simp [h,a,j.property.ne]

theorem compound_unit {S : Matrix Axis Axis ℂ} (h : IsUnit S) : IsUnit (compound S) := by
  apply IsUnit.of_mul_eq_one (compound S⁻¹)
  rw [← compound_mul,mul_nonsing_inv S ((isUnit_iff_isUnit_det _).mp h),compound_one]

end
end TargetFree

#print axioms TargetFree.compound_mul
#print axioms TargetFree.compound_one
#print axioms TargetFree.compound_unit
