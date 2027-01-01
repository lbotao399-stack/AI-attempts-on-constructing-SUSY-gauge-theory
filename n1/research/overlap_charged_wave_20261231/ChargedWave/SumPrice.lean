import ChargedWave.Sum

/-! Exact price tests on the sum column. The upper test holds even if the coefficient has a phase. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

variable {tr : Trajectory} {R : Renormalization tr} {n : Names}
  {f g : Test} {h : ℝ} {m i N : ℕ} {u B ε b : ℝ}

theorem sum_small (z : Shift)
    (p : ‖scalar R n f g h m i N u‖ ≤ B) (price : B < ε * u^2) :
    rawSum R n f g h m i N z < ε * scale tr h m i N := by
  have step := mul_lt_mul_of_pos_right (p.trans_lt price) (scale_pos tr h m i N)
  rw [← scalar_cost R n f g h m i N z, mul_comm ε, mul_assoc] at step
  exact lt_of_mul_lt_mul_left step (sq_nonneg _)

theorem sum_large (z : Shift)
    (p : b ≤ ‖scalar R n f g h m i N u‖) (price : ε * u^2 < b) :
    ε * scale tr h m i N < rawSum R n f g h m i N z := by
  have step := mul_lt_mul_of_pos_right (price.trans_le p) (scale_pos tr h m i N)
  rw [← scalar_cost R n f g h m i N z, mul_comm ε, mul_assoc] at step
  exact lt_of_mul_lt_mul_left step (sq_nonneg _)

theorem threshold (p : 0 < ε) (B : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ u ≥ D, B < ε * u^2 := by
  refine ⟨max 1 (B/ε+1),lt_of_lt_of_le one_pos (le_max_left _ _),fun u h' => ?_⟩
  have r := le_of_max_le_left h'
  have s := le_of_max_le_right h'
  rw [mul_comm, ← div_lt_iff₀ p]
  exact (show B/ε < u by linarith only [s]).trans_le (by nlinarith only [r])

end ChargedWave

#print axioms ChargedWave.sum_small
#print axioms ChargedWave.sum_large
#print axioms ChargedWave.threshold
