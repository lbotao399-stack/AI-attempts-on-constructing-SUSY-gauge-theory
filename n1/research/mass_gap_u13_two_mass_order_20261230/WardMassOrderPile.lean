import XuGap.WardMassOrderTilt

/-!
# Determinant transport and the bottom contribution
-/

noncomputable section
open scoped BigOperators
open XuGap.WardResolvent
namespace XuGap.WardMassOrder

variable {I : Type*} [Fintype I]

def pile (a : I → ℝ) (v : ℝ) := ∏ i, bend v (a i)

theorem transport {a : I → ℝ} {v : ℝ} (hv : 0 < v) (ha : ∀ i, 0 ≤ a i)
    (ha' : ∀ i, a i ≤ 1) (h : ℝ) :
    pile a (step v h) = pile a v * row (tilt a v h) := by
  rw [pile,pile,row,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => single_step hv (ha i) (ha' i) h

theorem drive_tilt (a : I → ℝ) (v h : ℝ) :
    drive (tilt a v h) = h * ((∑ i, fraction v (a i)) / 4) := by
  rw [drive, ← mul_div_assoc, Finset.mul_sum]
  rfl

theorem bottom_le (a : I → ℝ) {v : ℝ} (hv : 0 < v) (h : ℝ) (S : Finset I)
    (hs : ∀ i ∈ S, a i = 0) :
    (S.card : ℝ) * h^2/32 ≤ drag (tilt a v h) := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 32)
  have he : (S.card:ℝ)*h^2 = ∑ i ∈ S, (tilt a v h i)^2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => by simp [tilt,hs i hi,fraction_zero hv]
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => sq_nonneg _

#print axioms XuGap.WardMassOrder.pile
#print axioms XuGap.WardMassOrder.transport
#print axioms XuGap.WardMassOrder.drive_tilt
#print axioms XuGap.WardMassOrder.bottom_le

end XuGap.WardMassOrder
