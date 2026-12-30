import XuGap.WardGramIncrement
import Mathlib.Analysis.Convex.Mul

/-!
# Keep the determinant root in the product estimate

Convexity for integer powers interpolates the divided contribution
of each mode with endpoints one and the ratio of the radii.
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardGram

theorem divided_power {r x : ℝ} (hr : 0 ≤ r) (h : 0 ≤ x) (h' : x ≤ 1) (N : ℕ) :
    (1 - (1-r)*x)^N ≤ 1 - (1-r^N)*x := by
  have h₀ := (convexOn_pow (𝕜 := ℝ) N).2 (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr hr) (sub_nonneg.mpr h') h (sub_add_cancel 1 x)
  simp only [smul_eq_mul,one_pow,mul_one] at h₀
  rw [show 1 - (1-r)*x = 1-x + x*r by ring,show 1 - (1-r^N)*x = 1-x + x*r^N by ring]
  exact h₀

theorem split_power {I : Type*} [Fintype I] (f : I → ℝ)
    (h : ∀ i, 0 ≤ f i) (h' : ∀ i, f i ≤ 1) {N : ℕ} (hn : 0 < N)
    {v r : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : v^N = ∏ i, (1 - (1-r^N)*f i)) : 1 - v ≤ (1-r) * ∑ i, f i := by
  let g := fun i => 1 - (1-r)*f i
  have h₀ (i) : 0 ≤ g i := sub_nonneg.mpr
    ((mul_le_of_le_one_right (sub_nonneg.mpr hr') (h' i)).trans (sub_le_self _ hr))
  have h₁ (i) : g i ≤ 1 := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hr') (h i))
  have hb : ∏ i, g i ≤ v := by
    apply le_of_pow_le_pow_left₀ hn.ne' hv
    rw [he,← Finset.prod_pow]
    exact Finset.prod_le_prod (fun i _ => pow_nonneg (h₀ i) _) fun i _ =>
      divided_power hr (h i) (h' i) N
  apply (sub_le_sub_left hb 1).trans
  simpa only [g,sub_sub_cancel,← Finset.mul_sum] using product_loss Finset.univ g h₀ h₁

#print axioms XuGap.WardGram.divided_power
#print axioms XuGap.WardGram.split_power

end XuGap.WardGram
