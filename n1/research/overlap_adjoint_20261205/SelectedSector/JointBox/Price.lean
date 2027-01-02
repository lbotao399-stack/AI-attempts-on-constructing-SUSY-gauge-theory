import JointBox.Scale

/-! Cancel two powers of the side after smoothing. The division uses only positive block length and the strictly positive branch threshold. -/
namespace XuGap.JointBox
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open scoped Classical
variable {L J : ℕ}

def unitCost (J : ℕ) (K δQ : ℝ) := 8 * factor J K / δQ

theorem cost_nonneg {K δQ : ℝ} (hk : 0 ≤ K) (hQ : 0 < δQ) :
    0 ≤ unitCost J K δQ := by
  unfold unitCost factor
  positivity

theorem price {K δQ r C F : ℝ} (hL : 0 < L) (hQ : 0 < δQ) (hF : 0 ≤ F)
    (hs : C ≤ factor J K * (L:ℝ)^2)
    (h : (L:ℝ)^4 * δQ * r ≤ 8 * (C * F)) :
    r ≤ unitCost J K δQ / (L:ℝ)^2 * F := by
  have a : (0:ℝ) < L := by exact_mod_cast hL
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (L:ℝ)^4 * δQ)
  refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hF)
    (by norm_num : (0:ℝ) ≤ 8)).trans (le_of_eq ?_))
  unfold unitCost
  field_simp

end
end XuGap.JointBox
#print axioms XuGap.JointBox.unitCost
#print axioms XuGap.JointBox.cost_nonneg
#print axioms XuGap.JointBox.price
