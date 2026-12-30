import SelectedSector.WindingCost
import SelectedSector.FixedLevel

/-! For each fixed level use the antiperiodic comparison on a finer
level. The error in the one-step estimate may converge arbitrarily
slowly at each fixed level. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

theorem winding_limit {D b c W : ℝ} (hD : 0 ≤ D) (hb : 1 < b) (hc : 0 < c)
    {d a r : ℕ → ℕ → ℝ} (pos : ∀ s N, 0 ≤ d s N)
    (ap : ∀ s, Tendsto (a s) atTop (𝓝 0))
    (number : ∀ s, Tendsto (r s) atTop (𝓝 0))
    (winding : ∀ s, ∀ᶠ N in atTop, d s N ≤ a s N + W * Real.exp (-(c*b^s)))
    (down : ∀ s, ∀ᶠ N in atTop,
      d s N ≤ Real.exp (D*((s:ℝ)+1)) * d (s+1) N + r s N)
    (s : ℕ) : Tendsto (d s) atTop (𝓝 0) := by
  let p := fun j : ℕ => Real.exp (D*(j:ℝ)^2)
  have small : Tendsto (fun m : ℕ => p m * (W*Real.exp (-(c*b^m)))) atTop (𝓝 0) :=
    (winding_summable hb hc D W).tendsto_atTop_zero
  have transfer (j : ℕ) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ N in atTop, p j * d j N ≤ p (j+1) * d (j+1) N + ε := by
    have ht : Tendsto (fun N => p j * r j N) atTop (𝓝 0) := by
      simpa using (number j).const_mul (p j)
    filter_upwards [down j,ht.eventually (ge_mem_nhds he)] with N h e
    exact (weighted_step hD (pos _ _) h).trans (add_le_add le_rfl e)
  have fine (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ m : ℕ in atTop, ∀ᶠ N in atTop, p m * d m N ≤ ε := by
    filter_upwards [small.eventually (ge_mem_nhds (half_pos he))] with m hm
    have ht : Tendsto (fun N => p m * a m N) atTop (𝓝 0) := by
      simpa using (ap m).const_mul (p m)
    filter_upwards [winding m,ht.eventually (ge_mem_nhds (half_pos he))] with N h e
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
    rw [mul_add,← add_halves ε]
    exact add_le_add e hm
  have lim : Tendsto (fun N => p s * d s N) atTop (𝓝 0) :=
    fixed_level_zero (d := fun j N => p j * d j N)
      (fun _ _ => mul_nonneg (Real.exp_pos _).le (pos _ _)) transfer fine s
  have hp : p s ≠ 0 := (Real.exp_pos _).ne'
  simpa only [mul_div_cancel_left₀ _ hp,zero_div] using lim.div_const (p s)

#print axioms XuGap.SelectedSector.winding_limit
end XuGap.SelectedSector
