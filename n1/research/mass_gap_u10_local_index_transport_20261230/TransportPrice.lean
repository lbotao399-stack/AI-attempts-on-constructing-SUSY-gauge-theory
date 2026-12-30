import Mathlib

/-! Recover the same unscaled exponent on the next box. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {ι : Type*} [Fintype ι]


def tally (w y : ι → ℝ) := ∑ i, w i * y i

def remainder (w : ι → ℝ) (γ : ℝ) (i : ι) := 1 - γ * w i

def release (E A H : ι → ℝ) := ∑ i, (E i - A i + H i)

def retained (w E A H : ι → ℝ) (γ : ℝ) :=
  ∑ i, (remainder w γ i) * (E i - A i + H i)

omit [Fintype ι] in
theorem remaining (w : ι → ℝ) (γ : ℝ) (i : ι)
    (hg : 0 ≤ γ) (hγ : γ ≤ 15/16) (hw : w i ≤ 1) :
    1/16 ≤ remainder w γ i := by
  unfold remainder
  linarith only [mul_le_of_le_one_right hg hw,hγ]

theorem regroup (w E A H : ι → ℝ) (γ : ℝ) :
    - release E A H + γ * tally w E =
      - retained w E A H γ + γ * (tally w A - tally w H) := by
  unfold release retained remainder tally
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem carry (w E A H : ι → ℝ) (γ : ℝ)
    {x y n e B g d s q : ℝ} (hγ : 0 ≤ γ) (hn : 0 ≤ n)
    (hf : x+n-y = tally w E + e)
    (he : γ * |e| ≤ B + d)
    (hr : B + g - s ≤ retained w E A H γ)
    (hu : tally w A - tally w H ≤ q) :
    - release E A H + γ * x ≤ γ * y - g + d + s + γ*q := by
  have ht := congrArg (fun a : ℝ => γ*a) hf
  dsimp at ht
  linarith only [regroup w E A H γ, ht, hr,
    (mul_le_mul_of_nonneg_left (le_abs_self e) hγ).trans he,
    mul_nonneg hγ hn, mul_le_mul_of_nonneg_left hu hγ]

#print axioms XuGap.LocalIndex.tally
#print axioms XuGap.LocalIndex.remainder
#print axioms XuGap.LocalIndex.release
#print axioms XuGap.LocalIndex.retained
#print axioms XuGap.LocalIndex.remaining
#print axioms XuGap.LocalIndex.regroup
#print axioms XuGap.LocalIndex.carry

end XuGap.LocalIndex
end
