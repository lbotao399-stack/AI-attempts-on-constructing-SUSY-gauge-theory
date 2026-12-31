import TargetProductPeriods.PhysicalGrid

/-! Arbitrary diverging physical periods with the divisibility and support conditions needed for Step 11. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def tiledSize (B : ℕ+) (M : ℕ → ℕ → ℕ+) (m n : ℕ) := M m n * 2 * B

theorem tiled_growth (B : ℕ+) {M : ℕ → ℕ → ℕ+}
    (hM : ∀ m, Tendsto (fun n => (M m n : ℝ)) atTop atTop) (m : ℕ) :
    Tendsto (fun n => (tiledSize B M m n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ (hM m)
  intro n
  have hB : (1:ℝ) ≤ B := by exact_mod_cast B.property
  simp only [tiledSize,PNat.mul_coe,Nat.cast_mul]
  have ht : (1:ℝ) ≤ ((↑(2:ℕ+):ℕ):ℝ) := by norm_num
  exact (le_mul_of_one_le_right (by positivity) ht).trans
    (le_mul_of_one_le_right (by positivity) hB)

end
end TargetReconstruction.UniformOrder
