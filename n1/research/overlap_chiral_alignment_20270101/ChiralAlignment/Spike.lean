import ChiralAlignment.Coordinates
import ChiralAlignment.Stable

/-! A negative control for uniform tails. Even on the genuine two free coordinates a single mixing step sent out to the last level survives every preceding observation. -/

noncomputable section

open Filter Topology Set Function
open ChargedWave
namespace ChiralAlignment

def spike (q j : ℕ) : Step := ⟨1,if j = q then 1/4 else 0⟩

theorem moves (j : ℕ) : ∀ᶠ q in atTop, (spike q j).mix = 0 := by
  filter_upwards [eventually_gt_atTop j] with q h using if_neg h.ne

theorem limited (q : ℕ) : (∑ j ∈ Finset.range (q+1), |(spike q j).mix|) = 1/4 := by
  rw [Finset.sum_eq_single q]
  · norm_num [spike]
  · intro j _ h
    simp [spike,h]
  · simp

theorem prefix_clean (q : ℕ) : Drift (spike q) q 1 0 := by
  have f (j : ℕ) (k : j < q) : (spike q j).even = 1 ∧ (spike q j).odd = 1 := by
    simp [spike,k.ne,Step.even,Step.odd]
  have a : ChargedWave.cost (spike q) q Step.even = 0 :=
    Finset.sum_eq_zero fun j h => by rw [(f _ (Finset.mem_range.mp h)).1,Real.log_one]
  have b : ChargedWave.cost (spike q) q Step.odd = 0 :=
    Finset.sum_eq_zero fun j h => by rw [(f _ (Finset.mem_range.mp h)).2,Real.log_one]
  exact ⟨one_pos,fun j h => (f j h).1.symm ▸ one_pos,fun j h => (f j h).2.symm ▸ one_pos,
    by simp [a],by simp [a,b]⟩

theorem spike_tail (q : ℕ) : tail (spike q) q (q+1) = 3/5 := by
  have h : Finset.Ico q (q+1) = {q} := by ext; simp
  norm_num [tail,h,spike,Step.odd,Step.even]

theorem leakage (q : ℕ) :
    detect (turn (tail (spike q) q (q+1)) (x,y)).1 = -(1/5:ℂ) := by
  rw [spike_tail]
  change detect (mixBy _ x y) = _
  rw [row,picks]
  norm_num

theorem no_budget :
    ¬ ∃ b : ℕ → ℝ, Summable b ∧ ∀ᶠ q in atTop, Allow (spike q) b q (q+1) := by
  rintro ⟨b,u,h⟩
  obtain ⟨q,qh,g⟩ := (h.and (uniform u (show (0:ℝ) < 1/3 by norm_num))).exists
  have z := g _ _ qh
  rw [spike_tail,Real.norm_eq_abs] at z
  linarith [(abs_lt.mp z).1]

end ChiralAlignment

#print axioms ChiralAlignment.moves
#print axioms ChiralAlignment.limited
#print axioms ChiralAlignment.prefix_clean
#print axioms ChiralAlignment.spike_tail
#print axioms ChiralAlignment.leakage
#print axioms ChiralAlignment.no_budget
