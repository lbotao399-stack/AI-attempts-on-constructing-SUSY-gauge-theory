import XuGap.WardImbalanceExcess

/-!
# Absorb a fourth-moment remainder at small occupation probability
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

def occupied (x : ℝ) : ℝ := if x = 0 then 0 else 1

theorem occupied_nn (x : ℝ) : 0 ≤ occupied x := by
  unfold occupied
  split <;> norm_num

theorem tangent (x L : ℝ) :
    2*L*x^2 ≤ x^4 + L^2 * occupied x := by
  by_cases h : x = 0
  · simp [occupied,h]
  rw [occupied,if_neg h,mul_one]
  linarith only [sq_nonneg (x^2 - L)]

theorem bounded_absorption {V p W E : ℝ} (hv : 0 ≤ V) (he : 0 ≤ E)
    (hm : W ≤ 3*V^2 + 16*V + E)
    (ht : ∀ L : ℝ, 2*L*V ≤ W + L^2 * p) :
    (1-3*p)*V ≤ 16*p + E/16 := by
  have hx := ht (3*V+16)
  have hl : 0 < 3*V+16 := by linarith
  apply le_of_mul_le_mul_left _ hl
  linarith only [hx,hm,mul_nonneg hv he]

theorem absorption {V p W E : ℝ} (hv : 0 ≤ V) (he : 0 ≤ E) (hp : p ≤ 1/6)
    (hm : W ≤ 3*V^2 + 16*V + E)
    (ht : ∀ L : ℝ, 2*L*V ≤ W + L^2 * p) :
    V ≤ 32*p + E/8 := by
  linarith only [bounded_absorption hv he hm ht,
    mul_le_mul_of_nonneg_right hp hv]

#print axioms XuGap.WardImbalance.occupied
#print axioms XuGap.WardImbalance.occupied_nn
#print axioms XuGap.WardImbalance.tangent
#print axioms XuGap.WardImbalance.bounded_absorption
#print axioms XuGap.WardImbalance.absorption

end XuGap.WardImbalance
