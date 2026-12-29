import Mathlib

/-! Literal index preserving long placement in occupied Reset §3.
All unit classical atoms retain anchor/function; only their cover and
indicator change. Short affine Hessian sees no long support, while
fixed gauge test sees all labels. Signed old-indicator changes are
retained exactly at physical configurations. -/
noncomputable section
namespace XuGap.ActualU03ResetLongSupport948
open scoped BigOperators
variable {I : Type*} [Fintype I]

def shortRead (m : ℕ) (cover : I → ℕ) (H : I → ℝ) : ℝ :=
  ∑ i, if cover i < m then H i else 0

def gaugeRead (G : I → ℝ) : ℝ := ∑ i,G i

def longCover (m : ℕ) (cover : I → ℕ) (i : I) : ℕ :=
  max m (cover i)

theorem short_long_zero (m : ℕ) (cover : I → ℕ) (H : I → ℝ) :
    shortRead m (longCover m cover) H = 0 := by
  unfold shortRead
  apply Finset.sum_eq_zero
  intro i _
  have h : m ≤ longCover m cover i := le_max_left _ _
  simp [not_lt.mpr h]

theorem same_gauge_all_labels (G G' : I → ℝ) (h : ∀ i,G' i=G i) :
    gaugeRead G'=gaugeRead G := Finset.sum_congr rfl (fun i _ => h i)

/-- Original atoms may have their regular mask changed, and the
actual clipped action need not equal the unmasked atom. The entire
discrepancy is explicit and retained only once. -/
theorem physical_long_restore (actual f χ χ' : I → ℝ) :
    (∑ i,actual i) =
    (∑ i,(χ' i*f i)) + (∑ i,((χ i-χ' i)*f i)) +
    (∑ i,(actual i-χ i*f i)) := by
  calc
    _ = ∑ i,(χ' i*f i+(χ i-χ' i)*f i+(actual i-χ i*f i)) :=
      Finset.sum_congr rfl (fun i _=>by ring)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib]

theorem old_mask_difference_supported (χ χ' f : ℝ) (h:χ=χ') :
    (χ-χ')*f=0 := by simp [h]

end XuGap.ActualU03ResetLongSupport948
end

#print axioms XuGap.ActualU03ResetLongSupport948.short_long_zero
#print axioms XuGap.ActualU03ResetLongSupport948.same_gauge_all_labels
#print axioms XuGap.ActualU03ResetLongSupport948.physical_long_restore
#print axioms XuGap.ActualU03ResetLongSupport948.old_mask_difference_supported
