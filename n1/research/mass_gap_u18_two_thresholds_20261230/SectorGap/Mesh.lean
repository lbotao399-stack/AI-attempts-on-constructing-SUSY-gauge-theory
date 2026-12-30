import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite sampling before taking the cutoff away

There are N+1 cells at cutoff N. An error is negligible uniformly
over those cells at fixed physical period. No uniformity in the
physical period is built into this definition.
-/

noncomputable section
open Set Filter Topology
namespace SectorGap.EnergyGrid

def width (l r : ℝ) (N : ℕ) := (r-l) / ((N:ℝ)+1)
def node (l r : ℝ) (N k : ℕ) := l + k * width l r N

variable {l r x : ℝ}

theorem width_pos (h : l < r) (N : ℕ) : 0 < width l r N :=
  div_pos (sub_pos.mpr h) (by positivity)

theorem width_zero (l r : ℝ) : Tendsto (width l r) atTop (𝓝 0) := by
  simpa [width,mul_div_assoc] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r-l)

theorem end_width (l r : ℝ) (N : ℕ) :
    ((N:ℝ)+1) * width l r N = r-l :=
  mul_div_cancel₀ _ (by positivity)

theorem next_node (l r : ℝ) (N k : ℕ) :
    node l r N (k+1) = node l r N k + width l r N := by
  unfold node
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]

theorem cell (h : l < r) {N k : ℕ} (hk : k ≤ N) :
    l ≤ node l r N k ∧ node l r N k < node l r N (k+1) ∧ node l r N (k+1) ≤ r := by
  have w := width_pos h N
  refine ⟨le_add_of_nonneg_right (by positivity), by rw [next_node]; exact lt_add_of_pos_right _ w,?_⟩
  have m : (↑(k+1) : ℝ) ≤ (N : ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hk
  unfold node
  linarith [mul_le_mul_of_nonneg_right m w.le,end_width l r N]

theorem follow (h : x ∈ Ioo l r) :
    ∃ k : ℕ → ℕ, (∀ N, k N ≤ N) ∧ Tendsto (fun N => node l r N (k N)) atTop (𝓝 x) := by
  let k := fun N => ⌊(x-l)/width l r N⌋₊
  have bounds (N : ℕ) : node l r N (k N) ≤ x ∧ x ≤ node l r N (k N) + width l r N := by
    have w := width_pos (h.1.trans h.2) N
    have hl : (k N : ℝ) * width l r N ≤ x-l :=
      (le_div_iff₀ w).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr h.1.le) w.le))
    have hr : x-l < ((k N:ℝ)+1) * width l r N :=
      (div_lt_iff₀ w).mp (Nat.lt_floor_add_one _)
    rw [add_mul,one_mul] at hr
    unfold node
    exact ⟨by linarith,by linarith⟩
  refine ⟨k,fun N => ?_,?_⟩
  · have w := width_pos (h.1.trans h.2) N
    have t := (bounds N).1
    unfold node at t
    have z : (k N:ℝ) < (N:ℝ)+1 :=
      (mul_lt_mul_iff_of_pos_right w).mp (by linarith [h.2,end_width l r N])
    exact Nat.le_of_lt_succ (by exact_mod_cast z)
  · have a : Tendsto (fun n => x - width l r n) atTop (𝓝 x) := by
      simpa using (width_zero l r).const_sub x
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le a tendsto_const_nhds
      (fun n => sub_le_iff_le_add.mpr (bounds n).2) (fun n => (bounds n).1)

def VanishesAbove (q : ℕ → ℕ → ℝ) : Prop :=
  ∀ b > 0, ∀ᶠ N in atTop, ∀ k ≤ N, q N k ≤ b

variable {q : ℕ → ℕ → ℝ}

theorem VanishesAbove.limit (h : VanishesAbove q)
    {c k : ℕ → ℕ} (hc : StrictMono c) (hk : ∀ j, k j ≤ c j)
    {u : ℝ} (t : Tendsto (fun j => q (c j) (k j)) atTop (𝓝 u)) : u ≤ 0 := by
  by_contra! pos
  have m := hc.tendsto_atTop.eventually (h (u/2) (half_pos pos))
  obtain ⟨j,hj,z⟩ := (m.and (t.eventually (Ioi_mem_nhds (half_lt_self pos)))).exists
  exact not_le_of_gt z (hj _ (hk j))

theorem from_cells (h : ∀ c k : ℕ → ℕ, StrictMono c → (∀ j, k j ≤ c j) →
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∃ u ≤ 0,
      Tendsto (fun j => q (c (d j)) (k (d j))) atTop (𝓝 u)) :
    VanishesAbove q := by
  intro b hb
  by_contra bad
  have f : ∃ᶠ N in atTop, ∃ k ≤ N, b < q N k := by
    rw [Filter.Frequently]
    simpa only [not_exists,not_lt,not_and] using bad
  obtain ⟨c,hc,off⟩ := extraction_of_frequently_atTop f
  choose k hk hc' using off
  obtain ⟨d,_,u,hu,t⟩ := h c k hc hk
  exact not_le_of_gt (hb.trans_le (ge_of_tendsto' t fun j => (hc' (d j)).le)) hu

end SectorGap.EnergyGrid
#print axioms SectorGap.EnergyGrid.follow
#print axioms SectorGap.EnergyGrid.cell
#print axioms SectorGap.EnergyGrid.VanishesAbove.limit
#print axioms SectorGap.EnergyGrid.from_cells
