import SelectedSector.WindingScalars

/-! The extensive winding scalars need not have separate limits.
Compare their exponentials after summing all depths. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {b c V L W : ℝ} {s N : ℕ}

theorem winding_difference (hb : 1 < b) (hc : 0 < c) (hL : 1 ≤ L)
    {z y : ℕ → ℕ → ℝ} (hz : ∀ N, ∀ s ≤ N, |z s N| ≤ W * Real.exp (-(c*b^s)))
    (hy : ∀ N, ∀ s ≤ N, |y s N| ≤ W * Real.exp (-(c*b^s)))
    (fixed : ∀ s, Tendsto (fun N => z s N - y s N) atTop (𝓝 0)) :
    Tendsto (fun N => windingSum V L z N - windingSum V L y N) atTop (𝓝 0) := by
  have h (N s : ℕ) (hs : s ≤ N) :
      |z s N - y s N| ≤ (W + W) * Real.exp (-(c*b^s)) := by
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (hz N s hs) (hy N s hs))
  have lim := winding_tannery (z := fun s N => z s N - y s N) (V:=V) hb hc hL h fixed
  apply lim.congr'
  refine Eventually.of_forall fun N => ?_
  simp only [windingSum,mul_sub,Finset.sum_sub_distrib]

theorem vanishing_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ‖f n‖ ≤ g n) : Tendsto f atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => norm_nonneg _) h

theorem winding_exp {x y : ℕ → ℝ} {M : ℝ} (hy : ∀ n, y n ≤ M)
    (h : Tendsto (fun n => x n - y n) atTop (𝓝 0)) :
    Tendsto (fun n => Real.exp (x n) - Real.exp (y n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => Real.exp (x n-y n)-1) atTop (𝓝 0) := by
    simpa only [Real.exp_zero,sub_self] using h.rexp.sub_const 1
  apply vanishing_bound (g := fun n => Real.exp M * ‖Real.exp (x n-y n)-1‖)
  · simpa only [norm_zero,mul_zero] using he.norm.const_mul (Real.exp M)
  · refine Eventually.of_forall fun n => ?_
    change ‖Real.exp (x n) - Real.exp (y n)‖ ≤ _
    rw [show Real.exp (x n) - Real.exp (y n) =
      Real.exp (y n) * (Real.exp (x n-y n)-1) by
        rw [mul_sub,←Real.exp_add,show y n + (x n-y n) = x n by abel,mul_one],norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hy n)) (norm_nonneg _)

#print axioms XuGap.SelectedSector.winding_difference
#print axioms XuGap.SelectedSector.vanishing_bound
#print axioms XuGap.SelectedSector.winding_exp
end XuGap.SelectedSector
