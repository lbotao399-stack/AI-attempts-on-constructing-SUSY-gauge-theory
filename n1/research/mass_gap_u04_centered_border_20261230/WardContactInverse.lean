import XuGap.WardGramBounds
import XuGap.CenteredAction

/-!
# Inverse and local contact form on physical slots
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.WardContact

theorem inverse_skew {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (ha : IsUnit A) (h : Aᵀ = -A) : (A⁻¹)ᵀ = -A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,h]
  apply Matrix.inv_eq_right_inv
  rw [neg_mul_neg,Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp ha)]

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)

theorem actual_unit (e : Even n) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) :
    IsUnit (majoranaMatrix U m) :=
  (ordered_unit _).mp (WardGram.kernel_unit β U m e ha hm)

theorem actual_skew (ha : gaugeDensity β U ≠ 0) :
    (majoranaMatrix U m)ᵀ = -majoranaMatrix U m := by
  ext i j
  have h := skew_majorana β U m ha (slotOrder n i) (slotOrder n j)
  simpa only [orderedMatrix,Equiv.symm_apply_apply,Matrix.transpose_apply,
    Matrix.neg_apply] using h

theorem centered_skew (e : Even n) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) :
    ((majoranaMatrix U m)⁻¹ + charge)ᵀ = - ((majoranaMatrix U m)⁻¹ + charge) := by
  rw [Matrix.transpose_add,inverse_skew _ (actual_unit β U m e ha hm)
    (actual_skew β U m ha),charge_transpose,neg_add]

#print axioms XuGap.WardContact.inverse_skew
#print axioms XuGap.WardContact.actual_unit
#print axioms XuGap.WardContact.actual_skew
#print axioms XuGap.WardContact.centered_skew

end XuGap.WardContact
