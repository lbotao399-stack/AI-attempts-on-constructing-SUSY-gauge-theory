import WeightedWindows.Inverse
import ColumnWeights.Compression
import WindowJets.Mean

/-! Absorb an entire relocation at the cost of a fixed part of the exponential rate in both Schur sums. -/
namespace XuGap.WeightedWindows
noncomputable section
open scoped BigOperators

open WindowJets WickJets Matrix
open ColumnWeights (Endpoints Precision)
open scoped ContDiff
open Filter Topology

variable {G I : Type} {τ : G → ℝ} {Z A R L : Matrix G G ℝ}
    {K N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

def toll (d : G → G → ℝ) (σ C : ℝ) : Matrix G G ℝ :=
  fun i j => C * Real.exp (σ*d i j)

variable [Fintype G] {d : G → G → ℝ} {ρ σ β C : ℝ}

theorem paid_bounds (b : Bounds d ρ A P) (g : Geometry d) (hc : 0 ≤ C)
    (le : σ+β ≤ ρ) :
    Bounds d β (pay (toll d σ C) A) (C*P) := by
  have q := b.shrink g le
  have e (i j : G) :
      pay (toll d σ C) A i j * Real.exp (β*d i j) =
      C*(A i j*Real.exp ((σ+β)*d i j)) := by
    unfold pay toll
    rw [add_mul,Real.exp_add]
    ring
  refine ⟨fun i j => mul_nonneg (mul_nonneg hc (Real.exp_nonneg _)) (b.nn i j),
    mul_nonneg hc b.cost,?_,?_⟩
  · intro i
    simp only [e,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (q.row i) hc
  intro j
  simp only [e,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (q.col j) hc

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.toll
#print axioms XuGap.WeightedWindows.paid_bounds
