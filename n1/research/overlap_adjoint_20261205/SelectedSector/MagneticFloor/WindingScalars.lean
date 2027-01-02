import SelectedSector.WindingLimit

/-! Vacuum energy §2(iv). Keep every scalar, including the flat
and entry scalars. Extend each row by zero above its own cutoff. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {b c V L W : ℝ} {s N : ℕ}

def windingSum (V L : ℝ) (z : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (N+1), (V * L^s)^4 * z s N

theorem winding_total (hb : 1 < b) (hc : 0 < c) (hL : 1 ≤ L)
    {z : ℕ → ℕ → ℝ} (h : ∀ N, ∀ s ≤ N, |z s N| ≤ W * Real.exp (-(c*b^s))) (N : ℕ) :
    |windingSum V L z N| ≤ ∑' s : ℕ, (V * L^s)^4 * (W * Real.exp (-(c*b^s))) := by
  have hn (s : ℕ) : 0 ≤ W * Real.exp (-(c*b^s)) := (abs_nonneg _).trans (h s s le_rfl)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ ((winding_volume hb hc L V W hL).sum_le_tsum (Finset.range (N+1))
    (fun j _ => mul_nonneg (by positivity) (hn j)))
  refine Finset.sum_le_sum fun s hs => ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (V * L^s)^4 by positivity)]
  exact mul_le_mul_of_nonneg_left (h N s (Nat.le_of_lt_succ (Finset.mem_range.mp hs))) (by positivity)

theorem winding_tannery (hb : 1 < b) (hc : 0 < c) (hL : 1 ≤ L)
    {z : ℕ → ℕ → ℝ} (h : ∀ N, ∀ s ≤ N, |z s N| ≤ W * Real.exp (-(c*b^s)))
    (fixed : ∀ s, Tendsto (z s) atTop (𝓝 0)) :
    Tendsto (windingSum V L z) atTop (𝓝 0) := by
  let f (N s : ℕ) := if s ≤ N then (V*L^s)^4 * z s N else 0
  have hel (N : ℕ) : windingSum V L z N = ∑' s, f N s := by
    rw [tsum_eq_sum (s := Finset.range (N+1)) (fun s hs => ?_)]
    · refine Finset.sum_congr rfl fun s hs => ?_
      exact (if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hs))).symm
    · exact if_neg (fun he => hs (Finset.mem_range.mpr (Nat.lt_succ_of_le he)))
  have limit (s : ℕ) : Tendsto (fun N => f N s) atTop (𝓝 0) := by
    have hz : Tendsto (fun N => (V*L^s)^4 * z s N) atTop (𝓝 0) := by
      simpa only [mul_zero] using (fixed s).const_mul ((V*L^s)^4)
    apply hz.congr'
    filter_upwards [eventually_ge_atTop s] with N hN
    exact (if_pos hN).symm
  have hbnd (N s : ℕ) : ‖f N s‖ ≤ (V*L^s)^4 * (W*Real.exp (-(c*b^s))) := by
    dsimp [f]
    split_ifs with he
    · rw [abs_mul,abs_of_nonneg (show 0 ≤ (V*L^s)^4 by positivity)]
      exact mul_le_mul_of_nonneg_left (h N s he) (by positivity)
    · rw [abs_zero]
      exact mul_nonneg (by positivity) ((abs_nonneg _).trans (h s s le_rfl))
  rw [funext hel]
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (f:=f) (g:=fun _ => 0)
    (winding_volume hb hc L V W hL) limit (Eventually.of_forall hbnd)

#print axioms XuGap.SelectedSector.windingSum
#print axioms XuGap.SelectedSector.winding_total
#print axioms XuGap.SelectedSector.winding_tannery
end XuGap.SelectedSector
