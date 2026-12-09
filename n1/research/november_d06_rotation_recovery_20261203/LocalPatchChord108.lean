import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace D06.LocalPatchChord108
theorem face_charge (n J D δ : ℝ) (hδ : 0 < δ) (hn : n*δ ≤ 12*D)
    (hD : D ≤ J*δ/24) : 2*n ≤ J := by
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_right h hδ]
theorem continuous_repin_budget (β D c : ℝ) (hb : 0 ≤ β)
    (h : D ≤ c*β/8) : 2*β*D-c*β^2/2 ≤ -(c*β^2/4) := by
  nlinarith [mul_le_mul_of_nonneg_left h hb]
#print axioms face_charge
#print axioms continuous_repin_budget
end D06.LocalPatchChord108
